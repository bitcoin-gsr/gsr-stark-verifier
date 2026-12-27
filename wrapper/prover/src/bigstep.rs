//! The prover of wrapper/big-step/bigstep.py: zerocheck, batching, and one WHIR opening of three tables.
use crate::field::*;
use crate::hash::{Perm, Poseidon, Suite, Transcript};
use crate::vm::{Machine, Row};
use crate::whir::*;
use crate::zc::{self, zerocheck, Code};
use crate::words;
use rayon::prelude::*;
use std::collections::HashMap;
use std::io::BufRead;
use std::sync::Arc;
use std::time::Instant;

struct Air {
    n: usize, c: usize, d: usize, publics: usize,
    evals: Vec<(usize, usize, usize, usize)>,      // table, column, 1 or 3 columns, row offset (not negative)
    numbers: Vec<u64>,
    code: Vec<(u8, u32, u32, u32)>,                // 0 add, 1 sub, 2 mul; destination and operands as slots
    result: usize, slots: usize,
    groups: Vec<(usize, usize, Vec<usize>)>,       // table, offset, values
    seeds: Vec<usize>, zeros: Vec<usize>,
}

fn load(path: &str) -> (Air, Vec<Row>) {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {}", path, e));
    let mut it = text.split_ascii_whitespace().map(|x| x.parse::<u64>().unwrap());
    let mut next = || it.next().expect("air file") as usize;
    let (n, c, d, publics, ne, nnum, ncode, ngroups, rounds, nrows) =
        (next(), next(), next(), next(), next(), next(), next(), next(), next(), next());
    let evals = (0..ne).map(|_| (next(), next(), next(), next())).collect();
    let numbers = (0..nnum).map(|_| next() as u64).collect();
    let code = (0..ncode).map(|_| (next() as u8, next() as u32, next() as u32, next() as u32)).collect();
    let result = next();
    let groups = (0..ngroups).map(|_| { let (t, o, k) = (next(), next(), next()); (t, o, (0..k).map(|_| next()).collect()) }).collect();
    let rows = (0..nrows).map(|_| {
        let (op, src, setb, word) = (next() as u8, next(), next() == 1, next() as u64);
        Row { op, src, setb, word, feed: (next() as u8, next()) }
    }).collect();
    let seeds = (0..rounds).map(|_| next()).collect();
    let zeros = (0..3).map(|_| next()).collect();
    (Air { n, c, d, publics, evals, numbers, code, result, slots: ne + 3 + publics + nnum + ncode, groups, seeds, zeros }, rows)
}

/// A table's file (rows of `width` words) as the hypercube values of its polynomial: row bits low.
fn table(path: &str, air: &Air) -> Vec<u64> {
    let (rows, n) = (words(path), 1usize << air.n);
    let width = rows.len() / n;
    assert!(rows.len() == width * n && width <= 1 << air.c, "{}", path);
    let mut out = vec![0u64; n << air.c];
    out.par_chunks_mut(n).take(width).enumerate().for_each(|(col, o)| for y in 0..n { o[y] = rows[y * width + col]; });
    out
}

struct Tr { mc: Machine, seeds: Vec<usize> }
impl Transcript<[u64; 4]> for Tr {
    fn absorb(&mut self, elems: &[u64]) { for c in elems.chunks(3) { self.mc.put([c[0], c[1], c[2]]); } }
    fn absorb_top(&mut self, top: &[[u64; 4]]) {
        self.mc.put([top[0][0], top[0][1], top[0][2]]);
        self.mc.put(lift(top[0][3]));
    }
    fn ext(&mut self) -> E { self.mc.challenge() }
    fn index(&mut self, round: usize, q: u32, bits: u32) -> usize { self.mc.index(self.seeds[round], q, bits) }
    fn grind(&mut self, _bits: u32) -> String { panic!("no grinding in the big step") }
    fn wants(&self) -> bool { true }
    fn queried(&mut self, round: usize, sum: E) { self.mc.given[round] = Some(sum); }
    fn weight(&mut self, w: E) { self.mc.given[self.seeds.len() - 1] = Some(w); }
}

pub fn run(perm: Arc<Perm>, pr: &Params, o: &HashMap<&str, &str>) {
    let (mut times, start) = (vec![], Instant::now());
    let mut lap = |name: &str, t0: Instant| times.push((name.to_string(), t0.elapsed().as_secs_f64()));
    let (air, rows) = load(o["air"]);
    let (n, big, d, ne) = (1usize << air.n, 1usize << (air.n + air.c), air.d, air.evals.len());
    assert_eq!(pr.m as usize, air.n + air.c);
    let h = Poseidon { p: perm.clone() };
    let publics = if o.contains_key("root-only") { vec![0; air.publics] } else { words(o["publics"]) };
    assert_eq!(publics.len(), air.publics);
    // given: sum{i} of the rounds but the last, the weight, the extension's generator, and what the last circuit
    // binds its constants with: the proof ends before that row, so any value serves
    let mut tr = Tr { mc: Machine::new(rows, perm, publics.clone(), pr.rounds() + 2), seeds: air.seeds.clone() };
    tr.mc.given[pr.rounds()] = Some([0, 1, 0]);
    tr.mc.given[pr.rounds() + 1] = Some(ZERO);
    let commit_table = |path: &str| {
        let values = table(path, &air);
        let (coeffs, tree) = commit_values(&h, &values, pr);
        (values, coeffs, tree)
    };
    let t0 = Instant::now();
    let mut tables = vec![commit_table(o["const"])];
    lap("commit constants", t0);
    if o.contains_key("root-only") {
        println!("root {}", tables[0].2.top(0)[0].map(|x| x.to_string()).join(" "));
        return;
    }
    let t0 = Instant::now();
    tables.push(commit_table(o["cm1"]));
    lap("commit stage 1", t0);
    let root1 = tables[1].2.top(0);
    tr.absorb_top(&root1);
    let (alpha, gamma) = (tr.ext(), tr.ext());
    println!("challenges {} {} {} {} {} {}", alpha[0], alpha[1], alpha[2], gamma[0], gamma[1], gamma[2]);
    let mut line = String::new();
    std::io::stdin().lock().read_line(&mut line).unwrap();
    let t0 = Instant::now();
    tables.push(commit_table(line.trim()));
    lap("commit stage 2", t0);
    let root2 = tables[2].2.top(0);
    tr.absorb_top(&root2);
    let vc = tr.ext();
    let tau: Vec<E> = (0..air.n).map(|_| tr.ext()).collect();

    // ---- zerocheck. rows: every value's column, a row of the trace after the other
    let t0 = Instant::now();
    let data = zc::rows(&air.evals, &[&tables[0].0, &tables[1].0, &tables[2].0], n);
    let code = Code { ne, consts: publics.iter().chain(&air.numbers).map(|x| lift(*x)).collect(), ops: air.code.clone(),
                      result: air.result, slots: air.slots, d };
    let mut zerocheck_msgs = vec![];
    let (rho, evals) = zerocheck(&code, data, &[alpha, gamma, vc], &tau, |cf| {
        for c in cf { tr.mc.put(*c); }
        zerocheck_msgs.push(list(cf, |e| js(*e)));
        tr.ext()
    });
    lap("zerocheck", t0);

    // ---- the values as one claim on the tables, and its sumcheck
    let t0 = Instant::now();
    for (_, _, ids) in &air.groups { for s in ids { tr.mc.put(evals[*s]); } }
    let (theta, vth) = (tr.ext(), tr.ext());
    let eqr = eq_table(&rho);
    let mut w: Vec<Vec<E>> = (0..3).map(|_| vec![ZERO; big]).collect();
    let mut outer = ONE;
    for (t, off, ids) in &air.groups {
        let mut g = outer;
        for s in ids {
            let (_, col, dim, _) = air.evals[*s];
            let mut gx = g;
            for k in 0..dim {
                w[*t][(col + k) * n..(col + k + 1) * n].par_iter_mut().enumerate()
                    .for_each(|(row, x)| *x = e_add(*x, e_mul(gx, eqr[(row + n - off) & (n - 1)])));
                gx = e_x(gx);
            }
            g = e_mul(g, theta);
        }
        outer = e_mul(outer, vth);
    }
    let mut f: Vec<Vec<E>> = tables.iter().map(|t| t.0.par_iter().map(|x| lift(*x)).collect()).collect();
    let (mut r, mut batching) = (vec![], vec![]);
    for _ in 0..pr.m {
        let (c0, c2) = f.iter().zip(&w).map(|(f, w)| f.par_chunks(2).zip(w.par_chunks(2))
            .map(|(f, w)| (e_mul(f[0], w[0]), e_mul(e_sub(f[1], f[0]), e_sub(w[1], w[0]))))
            .reduce(|| (ZERO, ZERO), |a, b| (e_add(a.0, b.0), e_add(a.1, b.1))))
            .fold((ZERO, ZERO), |a, b| (e_add(a.0, b.0), e_add(a.1, b.1)));
        tr.mc.put(c0);
        tr.mc.put(c2);
        let a = tr.ext();
        for t in f.iter_mut().chain(w.iter_mut()) {
            *t = t.par_chunks(2).map(|p| e_add(p[0], e_mul(a, e_sub(p[1], p[0])))).collect();
        }
        r.push(a);
        batching.push(format!("[{},{}]", js(c0), js(c2)));
    }
    let claims: Vec<E> = f.iter().map(|t| t[0]).collect();
    for c in &claims { tr.mc.put(*c); }
    let mu = tr.ext();
    lap("batching", t0);

    // ---- the opening
    let t0 = Instant::now();
    let mu2 = e_mul(mu, mu);
    let join = |k: usize| -> Vec<E> {
        let (a, b, c) = if k == 0 { (&tables[0].0, &tables[1].0, &tables[2].0) } else { (&tables[0].1, &tables[1].1, &tables[2].1) };
        (0..big).into_par_iter().map(|i| e_add(lift(a[i]), e_add(e_scale(b[i], mu), e_scale(c[i], mu2)))).collect()
    };
    let (fv, cv) = (join(0), join(1));
    let mut trees: Vec<Tree<Poseidon>> = tables.into_iter().map(|t| t.2).collect();
    let more: Vec<Tree<Poseidon>> = trees.drain(1..).collect();
    lap("tables", t0);
    let t0 = Instant::now();
    let opened = open_prove(&h, &mut tr, pr, cv, fv, eq_table(&r), trees.pop().unwrap(), &more);
    tr.mc.finish();
    for row in &air.zeros { assert!(tr.mc.val[*row] == ZERO, "the verifier's check at row {} fails", row); }
    lap("open", t0);
    times.extend(opened.times);
    times.push(("all".to_string(), start.elapsed().as_secs_f64()));
    let times = crate::times(&times);
    std::fs::write(o["out"], format!(
        "{{\"roots\":[{},{}],\"zerocheck\":[{}],\"evals\":{},\"batching\":[{}],\"claims\":{},\"opening\":{},\"times\":{}}}",
        h.show(&root1[0]), h.show(&root2[0]), zerocheck_msgs.join(","), list(&evals, |e| js(*e)), batching.join(","),
        list(&claims, |e| js(*e)), opened.json, times)).unwrap();
    println!("done {}", times);
}
