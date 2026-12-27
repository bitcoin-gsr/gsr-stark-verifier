//! The two hash suites of wrapper/last-circuit/whir.py: Merkle hashing, and for SHA-256 the Fiat-Shamir transcript.
use crate::field::*;
use sha2::{Digest, Sha256};

pub trait Suite: Sync + Send + Clone {
    type D: Copy + Send + Sync + PartialEq;
    fn leaf(&self, vals: &[u64]) -> Self::D;
    fn node(&self, l: &Self::D, r: &Self::D) -> Self::D;
    fn show(&self, d: &Self::D) -> String;
}

/// The prover's side of a transcript; D: a Merkle digest.
pub trait Transcript<D> {
    fn absorb(&mut self, elems: &[u64]);
    fn absorb_top(&mut self, top: &[D]);
    fn ext(&mut self) -> E;
    fn index(&mut self, round: usize, q: u32, bits: u32) -> usize;
    /// Finds a nonce and absorbs it.
    fn grind(&mut self, bits: u32) -> String;
    /// Whether the transcript takes the verifier's partial results (the big step's machine does).
    fn wants(&self) -> bool { false }
    /// The sum of a round's weight terms.
    fn queried(&mut self, _round: usize, _sum: E) {}
    /// The weight polynomial at the final point.
    fn weight(&mut self, _w: E) {}
}

// ---------------------------------------------------------------- SHA-256
#[derive(Clone)]
pub struct Sha { pub digest: usize, pub state: [u8; 32] }

fn sha(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts { h.update(p); }
    h.finalize().into()
}
fn bytes(elems: &[u64]) -> Vec<u8> { elems.iter().flat_map(|x| x.to_le_bytes()).collect() }
fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }

impl Sha {
    pub fn new(digest: usize) -> Self { Sha { digest, state: sha(&[b"last-circuit/v0"]) } }
    fn cut(&self, mut d: [u8; 32]) -> [u8; 32] { for b in &mut d[self.digest..] { *b = 0; } d }
}
impl Suite for Sha {
    type D = [u8; 32];
    fn leaf(&self, vals: &[u64]) -> [u8; 32] { self.cut(sha(&[&bytes(vals)])) }
    fn node(&self, l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] { self.cut(sha(&[&l[..self.digest], &r[..self.digest]])) }
    fn show(&self, d: &[u8; 32]) -> String { format!("\"{}\"", hex(&d[..self.digest])) }
}
impl Transcript<[u8; 32]> for Sha {
    fn absorb(&mut self, elems: &[u64]) { self.state = sha(&[&self.state, &bytes(elems)]); }
    fn absorb_top(&mut self, top: &[[u8; 32]]) {
        let joined: Vec<u8> = top.iter().flat_map(|d| d[..self.digest].to_vec()).collect();
        self.state = sha(&[&self.state, &joined]);
    }
    fn ext(&mut self) -> E {
        self.state = sha(&[&self.state]);
        let mut out = ZERO;
        for i in 0..3 {
            let mut b = [0u8; 16];
            b[..10].copy_from_slice(&self.state[10 * i..10 * i + 10]);
            out[i] = (u128::from_le_bytes(b) % P as u128) as u64;
        }
        out
    }
    fn index(&mut self, _round: usize, q: u32, bits: u32) -> usize {
        let h = sha(&[&self.state, &q.to_le_bytes()]);
        (u64::from_le_bytes(h[..8].try_into().unwrap()) & ((1u64 << bits) - 1)) as usize
    }
    fn grind(&mut self, bits: u32) -> String {
        use rayon::prelude::*;
        let base = self.state;
        let ok = |n: &u64| u64::from_le_bytes(sha(&[&base, &n.to_le_bytes()])[..8].try_into().unwrap()) >> (64 - bits) == 0;
        let n = (0..u64::MAX).into_par_iter().find_first(ok).unwrap();
        self.state = sha(&[&base, &n.to_le_bytes()]);
        format!("\"{}\"", hex(&n.to_le_bytes()))
    }
}

// ---------------------------------------------------------------- the permutation of width 8
#[derive(Clone)]
pub struct Perm { pub full: [[u64; 8]; 8], pub part: [u64; 22], pub diag: [u64; 8] }

#[inline(always)]
fn pow7(x: u64) -> u64 { let x2 = mul(x, x); let x3 = mul(x2, x); mul(mul(x3, x3), x) }
#[inline(always)]
fn external(s: &mut [u64; 8]) {
    let mut o = [0u64; 8];
    for c in [0usize, 4] {
        let (a, b, d, e) = (s[c], s[c + 1], s[c + 2], s[c + 3]);
        let (a2, b2, d2, e2) = (add(a, a), add(b, b), add(d, d), add(e, e));
        let (a4, b4, d4, e4) = (add(a2, a2), add(b2, b2), add(d2, d2), add(e2, e2));
        o[c] = add(add(add(a4, a), add(add(b4, b2), b)), add(d, add(e2, e)));                 // 5a + 7b + d + 3e
        o[c + 1] = add(add(a4, add(b4, b2)), add(d, e));                                       // 4a + 6b + d + e
        o[c + 2] = add(add(a, add(b2, b)), add(add(d4, d), add(add(e4, e2), e)));              // a + 3b + 5d + 7e
        o[c + 3] = add(add(a, b), add(d4, add(e4, e2)));                                       // a + b + 4d + 6e
    }
    for i in 0..8 { s[i] = add(add(o[i], o[i]), o[(i + 4) % 8]); }
}
impl Perm {
    pub fn load(path: &str) -> Self {
        let b = std::fs::read(path).expect("permutation constants");
        assert_eq!(b.len(), 8 * (64 + 22 + 8));
        let w: Vec<u64> = b.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        let mut p = Perm { full: [[0; 8]; 8], part: [0; 22], diag: [0; 8] };
        for r in 0..8 { p.full[r].copy_from_slice(&w[8 * r..8 * r + 8]); }
        p.part.copy_from_slice(&w[64..86]);
        p.diag.copy_from_slice(&w[86..94]);
        p
    }
    #[inline]
    pub fn perm(&self, mut s: [u64; 8]) -> [u64; 8] {
        external(&mut s);
        for r in 0..8 {
            if r == 4 {
                for j in 0..22 {
                    s[0] = pow7(add(s[0], self.part[j]));
                    let mut total = 0;
                    for x in s { total = add(total, x); }
                    for i in 0..8 { s[i] = add(total, mul(self.diag[i], s[i])); }
                }
            }
            for i in 0..8 { s[i] = pow7(add(s[i], self.full[r][i])); }
            external(&mut s);
        }
        s
    }
}

#[derive(Clone)]
pub struct Poseidon { pub p: std::sync::Arc<Perm> }
impl Suite for Poseidon {
    type D = [u64; 4];
    fn leaf(&self, vals: &[u64]) -> [u64; 4] {
        let mut s = [0u64; 8];
        for c in vals.chunks(4) {
            s[..4].fill(0);
            s[..c.len()].copy_from_slice(c);
            s = self.p.perm(s);
        }
        s[..4].try_into().unwrap()
    }
    fn node(&self, l: &[u64; 4], r: &[u64; 4]) -> [u64; 4] {
        let mut s = [0u64; 8];
        s[..4].copy_from_slice(l);
        s[4..].copy_from_slice(r);
        self.p.perm(s)[..4].try_into().unwrap()
    }
    fn show(&self, d: &[u64; 4]) -> String { format!("[{},{},{},{}]", d[0], d[1], d[2], d[3]) }
}
