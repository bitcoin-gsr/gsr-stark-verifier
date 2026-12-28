//! The prover of wrapper/last-circuit/whir.py: commit, and open_prove. Same transcript, same proof.
use crate::field::*;
use crate::hash::{Suite, Transcript};
use rayon::prelude::*;
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct Params {
    pub m: u32, pub log_blowup: u32, pub ks: Vec<u32>, pub queries: Vec<u32>, pub ood: u32,
    pub fold_pow: u32, pub query_pow: Vec<u32>,
}
impl Params {
    /// The grinding bits before round i's queries: one number for every round, or each round's.
    pub fn qpow(&self, i: usize) -> u32 { self.query_pow.get(i).copied().unwrap_or(0) }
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
    for p in a.chunks_exact_mut(2) { (p[0], p[1]) = (add(p[0], p[1]), sub(p[0], p[1])); }       // the twiddle is one
    let mut len = 4;
    while len <= n {
        let (half, stride) = (len / 2, tw.len() * 2 / len);
        for block in a.chunks_exact_mut(len) {
            let (lo, hi) = block.split_at_mut(half);
            for ((x, y), w) in lo.iter_mut().zip(hi).zip(tw.iter().step_by(stride)) {
                let v = mul(*y, *w);
                (*x, *y) = (add(*x, v), sub(*x, v));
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

/// The polynomial c at x: eight Horner chains, one for each exponent mod 8, which the CPU runs side by side.
fn eval(c: &[u64], x: u64) -> u64 {
    let (x8, mut acc) = (pow(x, 8), [0u64; 8]);
    for ch in c.chunks(8).rev() { for (a, v) in acc.iter_mut().zip(ch) { *a = add(mul(*a, x8), *v); } }
    acc.iter().rev().fold(0, |a, v| add(mul(a, x), *v))
}

/// A tree over the columns' values on the 2^depth-th roots of unity. values: by coset, a column after the other,
/// if they were kept; else cols has the columns' coefficients, and a queried leaf is evaluated again. layers start
/// at level low: a path's lower levels are hashed again from the 2^low leaves under its node.
pub struct Tree<S: Suite> { h: S, values: Vec<Vec<u64>>, cols: Vec<Vec<u64>>, depth: u32, low: u32, pub layers: Vec<Vec<S::D>> }

/// The stored levels of a tree have at most 2^KEPT nodes: past that the leaves' digests would be most of the
/// prover's memory.
const KEPT: u32 = 24;
impl<S: Suite> Tree<S> {
    pub fn leaf(&self, j: usize) -> Vec<u64> {
        if self.values.is_empty() {
            let x = pow(root(self.depth), j as u64);
            return self.cols.par_iter().map(|c| eval(c, x)).collect();
        }
        let s = self.values.len().trailing_zeros();
        self.values[j & ((1 << s) - 1)].chunks(1 << (self.depth - s)).map(|col| col[j >> s]).collect()
    }
    pub fn root(&self) -> S::D { self.layers[self.layers.len() - 1][0].clone() }
    pub fn path(&self, j: usize) -> Vec<S::D> {
        let mut out = vec![];
        if self.low > 0 {
            let base = j >> self.low << self.low;
            let mut level: Vec<S::D> = (base..base + (1 << self.low)).into_par_iter().map(|t| self.h.leaf(&self.leaf(t))).collect();
            let mut k = j - base;
            while level.len() > 1 {
                out.push(level[k ^ 1]);
                level = level.chunks(2).map(|c| self.h.node(&c[0], &c[1])).collect();
                k >>= 1;
            }
        }
        let mut j = j >> self.low;
        for layer in &self.layers[..self.layers.len() - 1] {
            out.push(layer[j ^ 1]);
            j >>= 1;
        }
        out
    }
}

/// lanes: the round's coefficients by coordinate (one lane for base-field coefficients, three for extension).
/// A column has 2^a coefficients and 2^s times as many values. They are computed a coset of the 2^a-th roots at a
/// time, by a transform of size 2^a, not 2^depth, and hashed right away. Past 2^3 times the coefficients the
/// values are not kept: they would be most of the prover's memory. 2^low cosets at a time give the nodes of level
/// low, the tree's lowest stored level.
pub fn commit<S: Suite>(h: &S, lanes: &[Vec<u64>], pr: &Params, i: usize) -> Tree<S> {
    let (k, depth) = (pr.ks[i], pr.depth(i));
    let a = (lanes[0].len() >> k).trailing_zeros();
    let (s, n, tw, w) = (depth - a, 1usize << a, twiddles(a), root(depth));
    let jobs: Vec<(usize, usize)> = (0..lanes.len()).flat_map(|l| (0..1usize << k).map(move |e| (l, e))).collect();
    let cols: Vec<Vec<u64>> = jobs.par_iter().map(|&(l, e)| lanes[l].iter().skip(e).step_by(1 << k).copied().collect()).collect();
    let low = depth.saturating_sub(KEPT).min(s);
    let (nodes, values): (Vec<Vec<S::D>>, Vec<Vec<Vec<u64>>>) = (0..1usize << (s - low)).into_par_iter().map_init(|| (vec![1u64; n], vec![0u64; cols.len() * n]), |(scale, values), g| {
        let mut kept = vec![];
        let digests: Vec<Vec<S::D>> = (g << low..(g + 1) << low).map(|c| {
            let wc = pow(w, c as u64);
            for t in 1..n { scale[t] = mul(scale[t - 1], wc); }
            values.par_chunks_mut(n).zip(&cols).for_each(|(v, p)| {
                for t in 0..n { v[t] = mul(p[t], scale[t]); }
                ntt(v, &tw);
            });
            if s <= 3 { kept.push(values.clone()); }
            (0..n).into_par_iter().with_min_len(64).map_init(|| vec![0u64; cols.len()], |leaf, u| {
                for (x, v) in leaf.iter_mut().zip(values.chunks(n)) { *x = v[u]; }
                h.leaf(leaf)
            }).collect()
        }).collect();
        // leaf c + (u << s) is the u-th of coset c; the group's 2^low cosets' u-th leaves are those under node g + (u << (s - low))
        let nodes = (0..n).into_par_iter().map(|u| {
            let mut level: Vec<S::D> = digests.iter().map(|d| d[u]).collect();
            while level.len() > 1 { level = level.chunks(2).map(|c| h.node(&c[0], &c[1])).collect(); }
            level[0]
        }).collect();
        (nodes, kept)
    }).unzip();
    let (m, values) = ((1usize << (s - low)) - 1, values.into_iter().flatten().collect());
    let mut layers = vec![(0..1usize << (depth - low)).into_par_iter().map(|j| nodes[j & m][j >> (s - low)]).collect::<Vec<_>>()];
    drop(nodes);
    while layers.last().unwrap().len() > 1 {
        let next = layers.last().unwrap().par_chunks(2).map(|c| h.node(&c[0], &c[1])).collect();
        layers.push(next);
    }
    let h = h.clone();
    if s <= 3 { Tree { h, values, cols: vec![], depth, low, layers } } else { Tree { h, values: vec![], cols, depth, low, layers } }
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
    let (mut roots, mut sumcheck, mut oods, mut leaves, mut paths, mut indices) = (vec![], vec![], vec![], vec![], vec![], vec![]);
    let (mut fold_nonces, mut nonces, mut final_coeffs, mut times) = (vec![], vec![], String::new(), vec![]);
    let (mut more_leaves, mut more_paths) = (String::from("[]"), String::from("[]"));
    roots.push(h.show(&tree.root()));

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
            let root = nx.root();
            roots.push(h.show(&root));
            tr.absorb_root(&root);
            z0s = (0..pr.ood).map(|_| tr.ext()).collect();
            let answers: Vec<E> = z0s.iter().map(|z| fold(&c, &pow_point(*z, n_vars))).collect();
            tr.absorb(&answers.iter().flatten().copied().collect::<Vec<_>>());
            oods.push(list(&answers, |e| js(*e)));
            next = Some(nx);
        }
        if pr.qpow(i) > 0 { nonces.push(tr.grind(pr.qpow(i))); }
        let t0 = Instant::now();
        let depth = pr.depth(i);
        let idx: Vec<usize> = (0..pr.queries[i]).map(|q| tr.index(i, q, depth)).collect();
        indices.push(list(&idx, |j| j.to_string()));
        leaves.push(list(&idx, |j| list(&tree.leaf(*j), |x| x.to_string())));
        paths.push(list(&idx, |j| list(&tree.path(*j), |d| h.show(d))));
        if i == 0 && !more.is_empty() {
            more_leaves = list(&idx, |j| list(more, |t| list(&t.leaf(*j), |x| x.to_string())));
            more_paths = list(&idx, |j| list(more, |t| list(&t.path(*j), |d| h.show(d))));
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
                if tr.wants() { terms.push((g, lift(z), point.len())); }
                let pt: Vec<u64> = (0..n_vars).map(|_| { let x = z; z = mul(z, z); x }).collect();
                let t = eq_table_base(&pt);
                if tr.wants() {                          // the polynomial at the point, from its values
                    sum = e_add(sum, e_mul(g, f.par_iter().zip(&t).map(|(f, x)| e_scale(*x, *f)).reduce(|| ZERO, e_add)));
                }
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
        "{{\"roots\":[{}],\"sumcheck\":[{}],\"ood\":[{}],\"leaves\":[{}],\"paths\":[{}],\"final_coeffs\":{},\"final_sumcheck\":[{}],\"fold_nonces\":[{}],\"nonces\":[{}],\"indices\":[{}],\"more_leaves\":{},\"more_paths\":{}}}",
        roots.join(","), sumcheck.join(","), oods.join(","), leaves.join(","), paths.join(","), final_coeffs,
        msgs.join(","), fold_nonces.join(","), nonces.join(","), indices.join(","), more_leaves, more_paths);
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
