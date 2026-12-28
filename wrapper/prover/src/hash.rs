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
    fn absorb_root(&mut self, root: &D);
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
fn bytes(elems: &[u64]) -> &[u8] {
    assert!(cfg!(target_endian = "little"));
    unsafe { std::slice::from_raw_parts(elems.as_ptr() as *const u8, 8 * elems.len()) }      // the words' bytes as they are in memory
}
fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }

impl Sha {
    pub fn new(digest: usize) -> Self { Sha { digest, state: sha(&[b"last-circuit/v0"]) } }
    fn cut(&self, mut d: [u8; 32]) -> [u8; 32] { for b in &mut d[self.digest..] { *b = 0; } d }
}
impl Suite for Sha {
    type D = [u8; 32];
    fn leaf(&self, vals: &[u64]) -> [u8; 32] { self.cut(sha(&[bytes(vals)])) }
    fn node(&self, l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] { self.cut(sha(&[&l[..self.digest], &r[..self.digest]])) }
    fn show(&self, d: &[u8; 32]) -> String { format!("\"{}\"", hex(&d[..self.digest])) }
}
impl Transcript<[u8; 32]> for Sha {
    fn absorb(&mut self, elems: &[u64]) {
        // ABSORB_CHUNK: the most words in one hash, as whir.CHUNK
        let step = std::env::var("ABSORB_CHUNK").map_or(elems.len(), |s| s.parse().expect("ABSORB_CHUNK")).max(1);
        if elems.is_empty() { self.state = sha(&[&self.state]); }
        for c in elems.chunks(step) { self.state = sha(&[&self.state, bytes(c)]); }
    }
    fn absorb_root(&mut self, root: &[u8; 32]) { self.state = sha(&[&self.state, &root[..self.digest]]); }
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
        const NONCE: usize = 5;                     // bytes, as whir.NONCE
        assert!((1..=36).contains(&bits));
        let ok = |n: &u64| u64::from_le_bytes(sha(&[&base, &n.to_le_bytes()[..NONCE]])[..8].try_into().unwrap()) >> (64 - bits) == 0;
        // GRIND names gpu/grind.swift's program, which finds the same nonce, the smallest, on the GPU
        let n = if let Ok(gpu) = std::env::var("GRIND") {
            let out = std::process::Command::new(gpu).args([hex(&base), bits.to_string()])
                .stderr(std::process::Stdio::inherit()).output().expect("GRIND does not run");
            String::from_utf8(out.stdout).unwrap().trim().parse().expect("GRIND gave no nonce")
        } else {
            (0u64..1 << (8 * NONCE - 16)).find_map(|b| (b << 16..(b + 1) << 16).into_par_iter().find_first(ok))
                .expect("no nonce")                 // every core in one stretch
        };
        assert!(n < 1 << (8 * NONCE) && ok(&n));
        self.state = sha(&[&base, &n.to_le_bytes()[..NONCE]]);
        format!("\"{}\"", hex(&n.to_le_bytes()[..NONCE]))
    }
}

// ---------------------------------------------------------------- the permutation of width 8
#[derive(Clone)]
pub struct Perm { pub full: [[u64; 8]; 8], pub part: [u64; 22], pub diag: [u64; 8] }

#[inline(always)]
fn pow7(x: u64) -> u64 { let x2 = mul(x, x); mul(mul(x2, x2), mul(x2, x)) }       // x^4 and x^3 do not wait for each other
/// The sums of a linear layer are taken in 128 bits and reduced once.
#[inline(always)]
fn external(s: &mut [u64; 8]) {
    let mut o = [0u128; 8];
    for c in [0usize, 4] {
        let (a, b, d, e) = (s[c] as u128, s[c + 1] as u128, s[c + 2] as u128, s[c + 3] as u128);
        let (t0, t1) = (a + b, d + e);                      // the matrix 5 7 1 3, 4 6 1 1, 1 3 5 7, 1 1 4 6
        let (t2, t3) = (2 * b + t1, 2 * e + t0);
        let (t4, t5) = (4 * t1 + t3, 4 * t0 + t2);
        (o[c], o[c + 1], o[c + 2], o[c + 3]) = (t3 + t5, t5, t2 + t4, t4);
    }
    for i in 0..8 { s[i] = reduce(2 * o[i] + o[(i + 4) % 8]); }
}
impl Perm {
    /// From the 64 + 22 + 8 constants.
    pub fn new(w: &[u64]) -> Self {
        assert_eq!(w.len(), 64 + 22 + 8);
        let mut p = Perm { full: [[0; 8]; 8], part: [0; 22], diag: [0; 8] };
        for r in 0..8 { p.full[r].copy_from_slice(&w[8 * r..8 * r + 8]); }
        p.part.copy_from_slice(&w[64..86]);
        p.diag.copy_from_slice(&w[86..94]);
        p
    }
    /// cell: every S-box output, in the order of gl.py's.
    #[inline(always)]
    pub fn perm_cells(&self, mut s: [u64; 8], mut cell: impl FnMut(u64)) -> [u64; 8] {
        external(&mut s);
        for r in 0..8 {
            if r == 4 {
                for j in 0..22 {
                    s[0] = pow7(add(s[0], self.part[j]));
                    cell(s[0]);
                    let total: u128 = s.iter().map(|x| *x as u128).sum();          // with a product, below 2^128
                    for i in 0..8 { s[i] = reduce(total + self.diag[i] as u128 * s[i] as u128); }
                }
            }
            for i in 0..8 {
                s[i] = pow7(add(s[i], self.full[r][i]));
                cell(s[i]);
            }
            external(&mut s);
        }
        s
    }
    #[inline]
    pub fn perm(&self, s: [u64; 8]) -> [u64; 8] { self.perm_cells(s, |_| ()) }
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
