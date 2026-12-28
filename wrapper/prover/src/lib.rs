//! The permutation for Python (wrapper/last-circuit/gl.py): it is most of the time of the last circuit's trace.
pub mod field;
pub mod hash;

/// consts: the permutation's 64 + 22 + 8 constants. io: 8 inputs, then room for the 86 S-box outputs and the
/// 8 outputs.
#[no_mangle]
pub extern "C" fn perm_cells(consts: &[u64; 94], io: &mut [u64; 102]) {
    let mut at = 8;
    let out = hash::Perm::new(consts).perm_cells(io[..8].try_into().unwrap(), |c| { io[at] = c; at += 1; });
    io[94..].copy_from_slice(&out);
}
