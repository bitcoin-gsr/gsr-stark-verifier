//! The prover of wrapper/last-circuit/argument.py: one commitment, a zerocheck over the rows, one WHIR opening.
use crate::field::*;
use crate::hash::{Sha, Transcript};
use crate::whir::*;
use crate::zc::{self, zerocheck, Code};
use crate::words;
use rayon::prelude::*;
use std::collections::HashMap;
use std::time::Instant;

/// The program file (wrapper/last-circuit/fast.py's export): the trace's shape, the values the constraints read
/// (table, column, 1 or 3 columns, row offset), the exponent of theta for those of the trace, and the code.
pub fn run(mut tr: Sha, pr: &Params, o: &HashMap<&str, &str>) {
    let (mut times, start) = (vec![], Instant::now());
    let mut lap = |name: &str, t0: Instant| times.push((name.to_string(), t0.elapsed().as_secs_f64()));
    let text = std::fs::read_to_string(o["prog"]).unwrap();
    let mut it = text.split_ascii_whitespace().map(|x| x.parse::<u64>().unwrap());
    let mut next = || it.next().expect("program file") as usize;
    let (n, ncols, d, ne, nconst, nops, ncur, nnxt) = (next(), next(), next(), next(), next(), next(), next(), next());
    let evals: Vec<(usize, usize, usize, usize)> = (0..ne).map(|_| (next(), next(), next(), next())).collect();
    let exps: Vec<usize> = (0..ncur + nnxt).map(|_| next()).collect();
    let consts: Vec<E> = (0..nconst).map(|_| [next() as u64, next() as u64, next() as u64]).collect();
    let ops: Vec<(u8, u32, u32, u32)> = (0..nops).map(|_| (next() as u8, next() as u32, next() as u32, next() as u32)).collect();
    let code = Code { ne, consts, ops, result: next(), slots: next(), d };
    let (rows, cbits) = (1usize << n, pr.m as usize - n);
    let big = 1usize << pr.m;
    assert!(ncols <= 1 << cbits);

    let t0 = Instant::now();
    let mut values = words(o["trace"]);                       // by column
    assert_eq!(values.len(), ncols * rows);
    values.resize(big, 0);
    let public = words(o["pub"]);
    let h = tr.clone();
    let (coeffs, tree) = commit_values(&h, &values, pr);
    lap("commit", t0);
    let t0 = Instant::now();
    for i in 0..32 { tr.state[i] = u8::from_str_radix(&o["state"][2 * i..2 * i + 2], 16).unwrap(); }
    tr.absorb_top(&tree.top(pr.cap(0)));
    let tau: Vec<E> = (0..n).map(|_| tr.ext()).collect();
    let lam = tr.ext();
    let data = zc::rows(&evals, &[&values, &public], rows);
    let mut msgs = vec![];
    let (rho, at_rho) = zerocheck(&code, data, &[lam], &tau, |cf| {
        tr.absorb(&cf.iter().flatten().copied().collect::<Vec<_>>());
        msgs.push(list(cf, |e| js(*e)));
        tr.ext()
    });
    lap("zerocheck", t0);
    let t0 = Instant::now();
    let sent = &at_rho[..ncur + nnxt];
    tr.absorb(&sent.iter().flatten().copied().collect::<Vec<_>>());
    let theta = tr.ext();
    let c = 1usize << cbits;
    let mut tp = vec![ONE; 2 * c + 1];
    for k in 1..tp.len() { tp[k] = e_mul(tp[k - 1], theta); }
    let (mut a, mut b) = (vec![ZERO; c], vec![ZERO; c]);
    a[ncols..].copy_from_slice(&tp[ncols..c]);
    for (s, &(_, col, dim, off)) in evals[..ncur + nnxt].iter().enumerate() {
        let mut x = tp[off * c + exps[s]];
        for k in 0..dim {
            if off == 0 { a[col + k] = x } else { b[col + k] = x }
            x = e_x(x);
        }
    }
    let eqr = eq_table(&rho);
    let mut w = vec![ZERO; big];
    w.par_chunks_mut(rows).enumerate().for_each(|(col, o)| {
        for y in 0..rows { o[y] = e_add(e_mul(a[col], eqr[y]), e_mul(b[col], eqr[(y + rows - 1) & (rows - 1)])); }
    });
    let f: Vec<E> = values.par_iter().map(|x| lift(*x)).collect();
    lap("weights", t0);
    let t0 = Instant::now();
    let opened = open_prove(&h, &mut tr, pr, coeffs.par_iter().map(|x| lift(*x)).collect(), f, w, tree, &[]);
    lap("open", t0);
    times.extend(opened.times);
    times.push(("all".to_string(), start.elapsed().as_secs_f64()));
    let times = crate::times(&times);
    std::fs::write(o["out"], format!("{{\"sumcheck\":[{}],\"cells\":{},\"next\":{},\"opening\":{},\"times\":{}}}",
        msgs.join(","), list(&sent[..ncur], |e| js(*e)), list(&sent[ncur..], |e| js(*e)), opened.json, times)).unwrap();
}
