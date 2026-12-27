//! The prover of wrapper/last-circuit/whir.py: commit, and open_prove. Same transcript, same proof.
use crate::field::*;
use crate::hash::{Suite, Transcript};
use rayon::prelude::*;
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct Params {
    pub m: u32, pub log_blowup: u32, pub ks: Vec<u32>, pub queries: Vec<u32>, pub ood: u32, pub caps: Vec<u32>,
    pub fold_pow: u32, pub query_pow: u32,
}
impl Params {
    pub fn cap(&self, i: usize) -> u32 { if self.caps.is_empty() { 0 } else { self.caps[i] } }
    pub fn rounds(&self) -> usize { self.ks.len() }
    pub fn m_final(&self) -> u32 { self.m - self.ks.iter().sum::<u32>() }
    pub fn depth(&self, i: usize) -> u32 { self.m + self.log_blowup - i as u32 - self.ks[i] }
    pub fn vars_after(&self, i: usize) -> u32 { self.m - self.ks[..=i].iter().sum::<u32>() }
}

/// Values on <root(log_n)> of the polynomial whose coefficients are a (in place).
pub fn ntt(a: &mut [u64], tw: &[u64]) {
    let n = a.len();
    let log_n = n.trailing_zeros();
    if log_n == 0 { return; }
    for i in 0..n {
        let j = i.reverse_bits() >> (usize::BITS - log_n);
        if i < j { a.swap(i, j); }
    }
    let mut len = 2;
    while len <= n {
        let (half, stride) = (len / 2, tw.len() * 2 / len);
        for s in (0..n).step_by(len) {
            for i in 0..half {
                let (u, v) = (a[s + i], mul(a[s + i + half], tw[i * stride]));
                a[s + i] = add(u, v);
                a[s + i + half] = sub(u, v);
            }
        }
        len <<= 1;
    }
}
pub fn twiddles(log_n: u32) -> Vec<u64> {
    let (w, mut t) = (root(log_n), vec![1u64; 1usize << log_n.saturating_sub(1)]);
    for i in 1..t.len() { t[i] = mul(t[i - 1], w); }
    t
}

pub struct Tree<S: Suite> { pub cols: Vec<Vec<u64>>, pub layers: Vec<Vec<S::D>> }
impl<S: Suite> Tree<S> {
    pub fn leaf(&self, j: usize) -> Vec<u64> { self.cols.iter().map(|c| c[j]).collect() }
    pub fn top(&self, cap: u32) -> Vec<S::D> { self.layers[self.layers.len() - 1 - cap as usize].clone() }
    pub fn path(&self, mut j: usize, cap: u32) -> Vec<S::D> {
        let mut out = vec![];
        for layer in &self.layers[..self.layers.len() - 1 - cap as usize] {
            out.push(layer[j ^ 1]);
            j >>= 1;
        }
        out
    }
}

/// lanes: the round's coefficients by coordinate (one lane for base-field coefficients, three for extension).
pub fn commit<S: Suite>(h: &S, lanes: &[Vec<u64>], pr: &Params, i: usize) -> Tree<S> {
    let (k, depth) = (pr.ks[i], pr.depth(i));
    let tw = twiddles(depth);
    let jobs: Vec<(usize, usize)> = (0..lanes.len()).flat_map(|l| (0..1usize << k).map(move |e| (l, e))).collect();
    let cols: Vec<Vec<u64>> = jobs.par_iter().map(|&(l, e)| {
        let mut col = vec![0u64; 1 << depth];
        for (t, x) in lanes[l].iter().skip(e).step_by(1 << k).enumerate() { col[t] = *x; }
        ntt(&mut col, &tw);
        col
    }).collect();
    let mut layers = vec![(0..1usize << depth).into_par_iter().map(|j| {
        let leaf: Vec<u64> = cols.iter().map(|c| c[j]).collect();
        h.leaf(&leaf)
    }).collect::<Vec<_>>()];
    while layers.last().unwrap().len() > 1 {
        let next = layers.last().unwrap().par_chunks(2).map(|c| h.node(&c[0], &c[1])).collect();
        layers.push(next);
    }
    Tree { cols, layers }
}

/// eq(point, x) for every x; point[0] pairs with the lowest index bit.
pub fn eq_table(point: &[E]) -> Vec<E> {
    let mut t = vec![ONE];
    for p in point {
        let hi: Vec<E> = t.par_iter().map(|x| e_mul(*x, *p)).collect();
        t.par_iter_mut().zip(&hi).for_each(|(x, h)| *x = e_sub(*x, *h));
        t.extend(hi);
    }
    t
}
fn eq_table_base(point: &[u64]) -> Vec<u64> {
    let mut t = vec![1u64];
    for p in point {
        let hi: Vec<u64> = t.par_iter().map(|x| mul(*x, *p)).collect();
        t.par_iter_mut().zip(&hi).for_each(|(x, h)| *x = sub(*x, *h));
        t.extend(hi);
    }
    t
}
pub fn pow_point(mut z: E, n: u32) -> Vec<E> {
    (0..n).map(|_| { let x = z; z = e_mul(z, z); x }).collect()
}
/// sum_e c[e] * prod(alphas[l] for the set bits l of e).
pub fn fold(c: &[E], alphas: &[E]) -> E {
    let mut c = c.to_vec();
    for a in alphas {
        c = c.par_chunks(2).map(|p| e_add(p[0], e_mul(*a, p[1]))).collect();
    }
    c[0]
}

pub fn js(e: E) -> String { format!("[{},{},{}]", e[0], e[1], e[2]) }
pub fn list<T>(xs: &[T], f: impl Fn(&T) -> String) -> String { format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(",")) }

pub struct Opened { pub json: String, pub times: Vec<(String, f64)> }

pub fn eq_eval(a: &[E], b: &[E]) -> E {
    a.iter().zip(b).fold(ONE, |acc, (x, y)| {
        let xy = e_mul(*x, *y);
        e_mul(acc, e_add(e_sub(e_sub(ONE, *x), *y), e_add(xy, xy)))
    })
}

/// tr has absorbed the commitments and whatever fixed the claim. c: the monomial coefficients of the opened
/// polynomial, which is the first tree's plus mu^t times the t-th of `more`; f: its values on the hypercube;
/// w: the weight's values there.
pub fn open_prove<S: Suite, T: Transcript<S::D>>(h: &S, tr: &mut T, pr: &Params, mut c: Vec<E>, mut f: Vec<E>, mut w: Vec<E>, mut tree: Tree<S>, more: &[Tree<S>]) -> Opened {
    let (mut point, mut terms): (Vec<E>, Vec<(E, E, usize)>) = (vec![], vec![]);
    let (mut roots, mut sumcheck, mut oods, mut leaves, mut paths) = (vec![], vec![], vec![], vec![], vec![]);
    let (mut fold_nonces, mut nonces, mut final_coeffs, mut times) = (vec![], vec![], String::new(), vec![]);
    let (mut more_leaves, mut more_paths) = (String::from("[]"), String::from("[]"));
    roots.push(list(&tree.top(pr.cap(0)), |d| h.show(d)));

    fn round<D, T: Transcript<D>>(tr: &mut T, f: &mut Vec<E>, w: &mut Vec<E>, c: &mut Vec<E>, grind: u32, point: &mut Vec<E>) -> (String, Option<String>) {
        let (c0, c2) = f.par_chunks(2).zip(w.par_chunks(2))
            .map(|(f, w)| (e_mul(f[0], w[0]), e_mul(e_sub(f[1], f[0]), e_sub(w[1], w[0]))))
            .reduce(|| (ZERO, ZERO), |a, b| (e_add(a.0, b.0), e_add(a.1, b.1)));
        tr.absorb(&[c0[0], c0[1], c0[2], c2[0], c2[1], c2[2]]);
        let nonce = if grind > 0 { Some(tr.grind(grind)) } else { None };
        let a = tr.ext();
        point.push(a);
        *f = f.par_chunks(2).map(|p| e_add(p[0], e_mul(a, e_sub(p[1], p[0])))).collect();
        *w = w.par_chunks(2).map(|p| e_add(p[0], e_mul(a, e_sub(p[1], p[0])))).collect();
        *c = c.par_chunks(2).map(|p| e_add(p[0], e_mul(a, p[1]))).collect();
        (format!("[{},{}]", js(c0), js(c2)), nonce)
    }

    for i in 0..pr.rounds() {
        let t0 = Instant::now();
        let (mut msgs, mut ns) = (vec![], vec![]);
        for _ in 0..pr.ks[i] {
            let (msg, nonce) = round(tr, &mut f, &mut w, &mut c, pr.fold_pow, &mut point);
            msgs.push(msg);
            ns.extend(nonce);
        }
        sumcheck.push(format!("[{}]", msgs.join(",")));
        fold_nonces.push(format!("[{}]", ns.join(",")));
        times.push((format!("sumcheck{}", i), t0.elapsed().as_secs_f64()));
        let (last, n_vars) = (i == pr.rounds() - 1, pr.vars_after(i));
        let flat: Vec<u64> = c.iter().flatten().copied().collect();
        let (mut next, mut z0s) = (None, vec![]);
        if last {
            final_coeffs = list(&c, |e| js(*e));
            tr.absorb(&flat);
        } else {
            let t0 = Instant::now();
            let lanes: Vec<Vec<u64>> = (0..3).map(|l| c.iter().map(|e| e[l]).collect()).collect();
            let nx = commit(h, &lanes, pr, i + 1);
            times.push((format!("commit{}", i + 1), t0.elapsed().as_secs_f64()));
            let top = nx.top(pr.cap(i + 1));
            roots.push(list(&top, |d| h.show(d)));
            tr.absorb_top(&top);
            z0s = (0..pr.ood).map(|_| tr.ext()).collect();
            let answers: Vec<E> = z0s.iter().map(|z| fold(&c, &pow_point(*z, n_vars))).collect();
            tr.absorb(&answers.iter().flatten().copied().collect::<Vec<_>>());
            oods.push(list(&answers, |e| js(*e)));
            next = Some(nx);
        }
        if pr.query_pow > 0 { nonces.push(tr.grind(pr.query_pow)); }
        let t0 = Instant::now();
        let (depth, cap) = (pr.depth(i), pr.cap(i));
        let idx: Vec<usize> = (0..pr.queries[i]).map(|q| tr.index(i, q, depth)).collect();
        leaves.push(list(&idx, |j| list(&tree.leaf(*j), |x| x.to_string())));
        paths.push(list(&idx, |j| list(&tree.path(*j, cap), |d| h.show(d))));
        if i == 0 && !more.is_empty() {
            more_leaves = list(&idx, |j| list(more, |t| list(&t.leaf(*j), |x| x.to_string())));
            more_paths = list(&idx, |j| list(more, |t| list(&t.path(*j, cap), |d| h.show(d))));
        }
        if !last {
            let gamma = tr.ext();
            let (omega, mut g, mut sum) = (root(depth), ONE, ZERO);
            for z in &z0s {
                g = e_mul(g, gamma);
                terms.push((g, *z, point.len()));
                let t = eq_table(&pow_point(*z, n_vars));
                w.par_iter_mut().zip(&t).for_each(|(w, x)| *w = e_add(*w, e_mul(g, *x)));
            }
            for j in &idx {
                g = e_mul(g, gamma);
                let mut z = pow(omega, *j as u64);
                if tr.wants() {
                    terms.push((g, lift(z), point.len()));
                    sum = e_add(sum, e_mul(g, fold(&c, &pow_point(lift(z), n_vars))));
                }
                let pt: Vec<u64> = (0..n_vars).map(|_| { let x = z; z = mul(z, z); x }).collect();
                let t = eq_table_base(&pt);
                w.par_iter_mut().zip(&t).for_each(|(w, x)| *w = e_add(*w, e_scale(*x, g)));
            }
            tr.queried(i, sum);
            tree = next.unwrap();
        }
        times.push((format!("queries{}", i), t0.elapsed().as_secs_f64()));
    }
    let msgs: Vec<String> = (0..pr.m_final()).map(|_| round(tr, &mut f, &mut w, &mut c, 0, &mut point).0).collect();
    if tr.wants() {
        let total = terms.iter().fold(ZERO, |acc, (g, z, start)|
            e_add(acc, e_mul(*g, eq_eval(&pow_point(*z, pr.m - *start as u32), &point[*start..]))));
        tr.weight(total);
    }
    let json = format!(
        "{{\"roots\":[{}],\"sumcheck\":[{}],\"ood\":[{}],\"leaves\":[{}],\"paths\":[{}],\"final_coeffs\":{},\"final_sumcheck\":[{}],\"fold_nonces\":[{}],\"nonces\":[{}],\"more_leaves\":{},\"more_paths\":{}}}",
        roots.join(","), sumcheck.join(","), oods.join(","), leaves.join(","), paths.join(","), final_coeffs,
        msgs.join(","), fold_nonces.join(","), nonces.join(","), more_leaves, more_paths);
    Opened { json, times }
}

/// The first commitment to a polynomial given by its hypercube values: (its monomial coefficients, the tree).
pub fn commit_values<S: Suite>(h: &S, values: &[u64], pr: &Params) -> (Vec<u64>, Tree<S>) {
    let mut coeffs = values.to_vec();
    coeff_table(&mut coeffs);
    let lanes = [coeffs];
    let tree = commit(h, &lanes, pr, 0);
    let [coeffs] = lanes;
    (coeffs, tree)
}

/// Monomial coefficients from hypercube values, in place.
pub fn coeff_table(t: &mut [u64]) {
    const GRAIN: usize = 1 << 14;
    let mut step = 1;
    while step < t.len() {
        if 2 * step <= GRAIN {
            t.par_chunks_mut(GRAIN.min(t.len())).for_each(|block| {
                for c in block.chunks_mut(2 * step) {
                    let (a, b) = c.split_at_mut(step);
                    for i in 0..step { b[i] = sub(b[i], a[i]); }
                }
            });
        } else {
            for c in t.chunks_mut(2 * step) {
                let (a, b) = c.split_at_mut(step);
                b.par_iter_mut().zip(a.par_iter()).for_each(|(b, a)| *b = sub(*b, *a));
            }
        }
        step <<= 1;
    }
}
