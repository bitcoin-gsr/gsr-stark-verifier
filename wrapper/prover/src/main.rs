//! Fast provers for the two steps of the ZisK wrapper. Their proofs are those of the Python provers, byte for byte.
//!
//!   prover last --digest 26 --m .. --blowup .. --ks .. --queries .. [--caps ..] [--fold-pow 20] [--query-pow 20]
//!               --prog file --trace file --pub file --state hex --out proof.json
//!       wrapper/last-circuit/argument.py's prove, from the transcript state after the constants. The parameters are
//!       the opening's.
//!   prover bigstep --perm perm.bin --air air.txt --const file --cm1 file --publics file --m .. --blowup .. --ks ..
//!                  --queries .. --out proof.json
//!       wrapper/big-step/bigstep.py's prove. Tables are files of rows. After committing to stage 1 it prints
//!       "challenges" and alpha and gamma, and reads the path of the stage-2 table from its input.
//!       With --root-only it prints the constants' commitment and stops.
//!
//! Files hold little-endian 64-bit words.
mod bigstep;
mod field;
mod hash;
mod last;
mod vm;
mod whir;
mod zc;
use hash::*;
use rayon::prelude::*;
use std::collections::HashMap;
use whir::*;

pub fn words(path: &str) -> Vec<u64> {
    let b = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {}", path, e));
    let w: Vec<u64> = b.par_chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    assert!(w.par_iter().all(|x| *x < field::P), "{}: a word is not a field element", path);
    w
}
pub fn times(t: &[(String, f64)]) -> String {
    format!("{{{}}}", t.iter().map(|(k, v)| format!("\"{}\":{:.3}", k, v)).collect::<Vec<_>>().join(","))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut o: HashMap<&str, &str> = HashMap::new();
    for p in args[2..].chunks(2) { o.insert(p[0].trim_start_matches("--"), &p[1]); }
    let num = |k: &str, d: u32| o.get(k).map(|v| v.parse().unwrap()).unwrap_or(d);
    let nums = |k: &str| -> Vec<u32> { o.get(k).map(|v| v.split(',').map(|x| x.parse().unwrap()).collect()).unwrap_or_default() };
    let pr = Params { m: num("m", 0), log_blowup: num("blowup", 1), ks: nums("ks"), queries: nums("queries"), ood: num("ood", 1),
                      caps: nums("caps"), fold_pow: num("fold-pow", 0), query_pow: num("query-pow", 0) };
    assert!(pr.ks.len() == pr.queries.len() && pr.ks.iter().sum::<u32>() <= pr.m);
    match args[1].as_str() {
        "last" => last::run(Sha::new(num("digest", 32) as usize), &pr, &o),
        "bigstep" => bigstep::run(std::sync::Arc::new(Perm::new(&words(o["perm"]))), &pr, &o),
        _ => panic!("last or bigstep"),
    }
}
