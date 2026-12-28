//! A zerocheck over the rows of a table: sum over rows of eq(tau, row) * code(row) = 0, the code straight-line.
use crate::field::*;
use crate::whir::eq_table;
use rayon::prelude::*;

/// Slots: the row's values (ne of them), then the challenges, then the constants, then the code's results.
/// An operation is (kind, destination, a, b): 0 a + b, 1 a - b, 2 a * b, 3 a times the first coordinate of b,
/// 4 a times X.
pub struct Code { pub ne: usize, pub consts: Vec<E>, pub ops: Vec<(u8, u32, u32, u32)>, pub result: usize, pub slots: usize, pub d: usize }

fn inverse(a: u64) -> u64 { pow(a, P - 2) }

/// Coefficients from the values at 0 .. d: the inverse of the Vandermonde matrix.
fn interpolation(d: usize) -> Vec<Vec<u64>> {
    let n = d + 1;
    let mut m: Vec<Vec<u64>> = (0..n).map(|x| (0..n).map(|j| pow(x as u64, j as u64)).chain((0..n).map(|i| (i == x) as u64)).collect()).collect();
    for i in 0..n {
        let piv = (i..n).find(|r| m[*r][i] != 0).unwrap();
        m.swap(i, piv);
        let k = inverse(m[i][i]);
        for x in m[i].iter_mut() { *x = mul(*x, k); }
        for r in 0..n {
            if r != i && m[r][i] != 0 {
                let (f, row) = (m[r][i], m[i].clone());
                for (x, y) in m[r].iter_mut().zip(&row) { *x = sub(*x, mul(f, *y)); }
            }
        }
    }
    m.into_iter().map(|row| row[n..].to_vec()).collect()
}

/// Every row's values, a row after the other. evals: (table, column, 1 or 3 columns, row offset); a table holds
/// its columns one after the other, n rows each.
pub fn rows(evals: &[(usize, usize, usize, usize)], tables: &[&[u64]], n: usize) -> Vec<E> {
    let ne = evals.len();
    let mut data = vec![ZERO; n * ne];
    data.par_chunks_mut(ne).enumerate().for_each(|(y, row)| {
        for (s, &(t, col, dim, off)) in evals.iter().enumerate() {
            let at = (y + off) & (n - 1);
            for k in 0..dim { row[s][k] = tables[t][(col + k) * n + at]; }
        }
    });
    data
}

/// data: every row's values, a row after the other. send: absorbs a round's message (the coefficients 1 .. d of
/// the round polynomial without its factor eq(tau, .)) and gives the round's challenge. Returns the point and
/// the values there.
pub fn zerocheck(code: &Code, mut data: Vec<E>, challenges: &[E], tau: &[E], mut send: impl FnMut(&[E]) -> E) -> (Vec<E>, Vec<E>) {
    let (ne, d) = (code.ne, code.d);
    let mut base = vec![ZERO; code.slots];
    base[ne..ne + challenges.len()].copy_from_slice(challenges);
    base[ne + challenges.len()..ne + challenges.len() + code.consts.len()].copy_from_slice(&code.consts);
    let (vinv, mut rho) = (interpolation(d), vec![]);
    for i in 0..tau.len() {
        let eq = eq_table(&tau[i + 1..]);
        let ys = data.par_chunks(2 * ne).zip(&eq).fold(|| (vec![ZERO; d + 1], base.clone(), vec![ZERO; ne]), |(mut ys, mut v, mut step), (pair, e)| {
            for s in 0..ne { v[s] = pair[s]; step[s] = e_sub(pair[ne + s], pair[s]); }
            for x in 0..=d {
                for &(op, dest, a, b) in &code.ops {
                    let (a, b) = (v[a as usize], v[b as usize]);
                    v[dest as usize] = match op {
                        0 => e_add(a, b), 1 => e_sub(a, b), 3 => e_scale(b[0], a), 4 => e_x(a),
                        // a factor of the base field, as every value of a row is in the first round, costs less
                        _ => match (a[1] | a[2], b[1] | b[2]) { (0, 0) => lift(mul(a[0], b[0])), (_, 0) => e_scale(b[0], a), (0, _) => e_scale(a[0], b), _ => e_mul(a, b) },
                    };
                }
                ys[x] = e_add(ys[x], e_mul(*e, v[code.result]));
                if x < d { for s in 0..ne { v[s] = e_add(v[s], step[s]); } }
            }
            (ys, v, step)
        }).map(|x| x.0).reduce(|| vec![ZERO; d + 1], |a, b| a.iter().zip(&b).map(|(x, y)| e_add(*x, *y)).collect());
        let cf: Vec<E> = (1..=d).map(|j| (0..=d).fold(ZERO, |acc, x| e_add(acc, e_scale(vinv[j][x], ys[x])))).collect();
        let r = send(&cf);
        data = data.par_chunks(2 * ne).flat_map_iter(|pair| (0..ne).map(move |s| e_add(pair[s], e_mul(r, e_sub(pair[ne + s], pair[s]))))).collect();
        rho.push(r);
    }
    (rho, data)
}
