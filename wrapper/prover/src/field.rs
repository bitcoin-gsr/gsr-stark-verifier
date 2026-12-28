//! Goldilocks and its cubic extension F_p[X]/(X^3 - X - 1), as wrapper/last-circuit/gl.py.
pub const P: u64 = 0xFFFF_FFFF_0000_0001;
const EPS: u64 = 0xFFFF_FFFF;

#[inline(always)]
pub fn add(a: u64, b: u64) -> u64 {
    let (s, c) = a.overflowing_add(b);
    let (t, d) = s.overflowing_sub(P);
    if c || !d { t } else { s }
}
#[inline(always)]
pub fn sub(a: u64, b: u64) -> u64 {
    let (s, c) = a.overflowing_sub(b);
    if c { s.wrapping_add(P) } else { s }
}
#[inline(always)]
pub fn reduce(x: u128) -> u64 {
    let (lo, hi) = (x as u64, (x >> 64) as u64);
    let (mut t, b) = lo.overflowing_sub(hi >> 32);
    if b { t = t.wrapping_sub(EPS); }
    let (r, c) = t.overflowing_add((hi & EPS) * EPS);
    let r = if c { r.wrapping_add(EPS) } else { r };
    if r >= P { r - P } else { r }
}
#[inline(always)]
pub fn mul(a: u64, b: u64) -> u64 { reduce(a as u128 * b as u128) }
pub fn pow(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 { r = mul(r, a); }
        a = mul(a, a);
        e >>= 1;
    }
    r
}
/// A root of unity of order 2^log_n (7 generates the multiplicative group).
pub fn root(log_n: u32) -> u64 {
    assert!(log_n <= 32, "no root of unity of order 2^{log_n}");
    pow(7, (P - 1) >> log_n)
}

pub type E = [u64; 3];
pub const ZERO: E = [0, 0, 0];
pub const ONE: E = [1, 0, 0];
#[inline(always)]
pub fn lift(a: u64) -> E { [a, 0, 0] }
#[inline(always)]
pub fn e_add(a: E, b: E) -> E { [add(a[0], b[0]), add(a[1], b[1]), add(a[2], b[2])] }
#[inline(always)]
pub fn e_sub(a: E, b: E) -> E { [sub(a[0], b[0]), sub(a[1], b[1]), sub(a[2], b[2])] }
#[inline(always)]
pub fn e_scale(c: u64, a: E) -> E { [mul(c, a[0]), mul(c, a[1]), mul(c, a[2])] }
#[inline(always)]
pub fn e_mul(a: E, b: E) -> E {
    let m = |x: u64, y: u64| x as u128 * y as u128;
    // each product is below 2^128 - 2^97, so sums of them are reduced one at a time
    let d3 = add(reduce(m(a[1], b[2])), reduce(m(a[2], b[1])));
    let d4 = reduce(m(a[2], b[2]));
    [
        add(reduce(m(a[0], b[0])), d3),
        add(add(reduce(m(a[0], b[1])), reduce(m(a[1], b[0]))), add(d3, d4)),
        add(add(reduce(m(a[0], b[2])), reduce(m(a[1], b[1]))), add(reduce(m(a[2], b[0])), d4)),
    ]
}
/// Times X: X^3 = X + 1.
#[inline(always)]
pub fn e_x(a: E) -> E { [a[2], add(a[0], a[2]), a[1]] }
