// The wrapper's proof-of-work search on the GPU (Metal), for the last proof's prover (../src/hash.rs):
//
//   grind <state: 64 hex digits> <bits>     prints the smallest n < 2^40 with
//                                           LE-u64(SHA-256(state || n as 5 LE bytes)[:8]) >> (64 - bits) == 0
//
//   swiftc -O grind.swift -o ../target/release/grind
//
// The message is 37 bytes, one block: words 0..7 are the state, word 8 the nonce's low four bytes, word 9 its fifth
// byte, which is fixed in a dispatch. The CPU computes rounds 0..7 and every part of the later rounds and of the
// message schedule that does not depend on word 8. The kernel is written out round by round. It stops after round
// 62, which gives the digest's second word, and runs round 63 only when that word passes.
import Foundation
import Metal

let K: [UInt32] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
let IV: [UInt32] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@inline(__always) func rotr(_ x: UInt32, _ n: UInt32) -> UInt32 { (x >> n) | (x << (32 - n)) }
func bS0(_ x: UInt32) -> UInt32 { rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22) }
func bS1(_ x: UInt32) -> UInt32 { rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25) }
func ss0(_ x: UInt32) -> UInt32 { rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3) }
func ss1(_ x: UInt32) -> UInt32 { rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10) }
func ch(_ e: UInt32, _ f: UInt32, _ g: UInt32) -> UInt32 { (e & f) ^ (~e & g) }
func maj(_ a: UInt32, _ b: UInt32, _ c: UInt32) -> UInt32 { (a & b) ^ (a & c) ^ (b & c) }

func known(_ j: Int) -> Bool { j <= 22 && j != 8 }        // schedule words that do not depend on word 8

/// What a dispatch reads: [0] its first nonce's low word, [1] the masks on the digest's second and [2] first word,
/// [8..15] the state after round 7 with round 8 begun, [16..29] K + W of rounds 9..22, [32..47] the known part of
/// the schedule words 23..38; later words have none. n4: the nonce's fifth byte.
func params(_ sw: [UInt32], n4: UInt32, base: UInt32, m1: UInt32, m0: UInt32) -> [UInt32] {
    var P = [UInt32](repeating: 0, count: 48)
    P[0] = base; P[1] = m1; P[2] = m0
    var W = [UInt32](repeating: 0, count: 64)
    for i in 0..<8 { W[i] = sw[i] }
    W[9] = n4 << 24 | 0x0080_0000
    W[15] = 37 * 8
    for i in 16...22 { W[i] = ss1(W[i - 2]) &+ W[i - 7] &+ ss0(W[i - 15]) &+ W[i - 16] }
    var s = IV
    for i in 0..<8 {
        let t1 = s[7] &+ bS1(s[4]) &+ ch(s[4], s[5], s[6]) &+ K[i] &+ W[i]
        let t2 = bS0(s[0]) &+ maj(s[0], s[1], s[2])
        s = [t1 &+ t2, s[0], s[1], s[2], s[3] &+ t1, s[4], s[5], s[6]]
    }
    // after round 7: (a..h) = (A7, A6, A5, A4, E7, E6, E5, E4)
    let p8 = s[7] &+ bS1(s[4]) &+ ch(s[4], s[5], s[6]) &+ K[8]
    P[8] = s[2]; P[9] = s[1]; P[10] = s[0]                 // A5 A6 A7
    P[11] = s[6]; P[12] = s[5]; P[13] = s[4]               // E5 E6 E7
    P[14] = p8 &+ bS0(s[0]) &+ maj(s[0], s[1], s[2])       // A8 - W8
    P[15] = s[3] &+ p8                                     // E8 - W8
    for i in 9...22 { P[16 + i - 9] = K[i] &+ W[i] }
    for i in 23...38 {
        var c: UInt32 = 0
        if known(i - 2) { c &+= ss1(W[i - 2]) }
        if known(i - 7) { c &+= W[i - 7] }
        if known(i - 15) { c &+= ss0(W[i - 15]) }
        if known(i - 16) { c &+= W[i - 16] }
        P[32 + i - 23] = c
    }
    return P
}

let THREADS = 1 << 17, PER = 128                           // 2^24 nonces a dispatch

/// A thread hashes PER nonces of the dispatch's 2^24; out keeps the smallest that passes, counted from the first.
func kernel() -> String {
    var s = """
    #include <metal_stdlib>
    using namespace metal;
    #define R(x, n) rotate((x), 32u - (n))
    #define BS0(x) (R(x, 2u) ^ R(x, 13u) ^ R(x, 22u))
    #define BS1(x) (R(x, 6u) ^ R(x, 11u) ^ R(x, 25u))
    #define SS0(x) (R(x, 7u) ^ R(x, 18u) ^ ((x) >> 3))
    #define SS1(x) (R(x, 17u) ^ R(x, 19u) ^ ((x) >> 10))
    #define CH(e, f, g) ((g) ^ ((e) & ((f) ^ (g))))

    kernel void grind(constant uint* P [[buffer(0)]], device atomic_uint* out [[buffer(1)]],
                      uint gid [[thread_position_in_grid]]) {
      const uint base = P[0], m1 = P[1], m0 = P[2];
      const uint a5 = P[8], a6 = P[9], a7 = P[10], e5 = P[11], e6 = P[12], e7 = P[13], ca8 = P[14], ce8 = P[15];
      const uint x7 = a7 ^ a6;

    """
    for i in 9...22 { s += "  const uint kw\(i) = P[\(16 + i - 9)];\n" }
    for i in 23...38 { s += "  const uint c\(i) = P[\(32 + i - 23)];\n" }
    s += """
      for (uint k = 0; k < \(PER)u; k++) {
        const uint j = k * \(THREADS)u + gid, n = base + j;
        const uint w8 = (n << 24) | ((n << 8) & 0x00ff0000u) | ((n >> 8) & 0x0000ff00u) | (n >> 24);
        const uint a8 = ca8 + w8, e8 = ce8 + w8;
        const uint x8 = a8 ^ a7;

    """
    func sched(_ i: Int, _ ind: String) -> String {
        var t = i <= 38 ? ["c\(i)"] : []                           // from word 39 on, nothing is known
        if !known(i - 2) { t.append("SS1(w\(i - 2))") }
        if !known(i - 7) { t.append("w\(i - 7)") }
        if !known(i - 15) { t.append("SS0(w\(i - 15))") }
        if !known(i - 16) { t.append("w\(i - 16)") }
        return "\(ind)const uint w\(i) = \(t.joined(separator: " + "));\n"
    }
    func round(_ i: Int, _ ind: String) -> String {
        let kw = i <= 22 ? "kw\(i)" : String(format: "0x%08xu + w\(i)", K[i])
        var r = "\(ind)const uint t\(i) = e\(i - 4) + BS1(e\(i - 1)) + CH(e\(i - 1), e\(i - 2), e\(i - 3)) + \(kw);\n"
        if i < 63 { r += "\(ind)const uint e\(i) = a\(i - 4) + t\(i);\n" }
        // Maj(a, b, c) = b ^ ((a ^ b) & (b ^ c)), and this round's b ^ c was the last round's a ^ b
        r += "\(ind)const uint a\(i) = t\(i) + BS0(a\(i - 1)) + (a\(i - 2) ^ (x\(i - 1) & x\(i - 2)));\n"
        if i < 63 { r += "\(ind)const uint x\(i) = a\(i) ^ a\(i - 1);\n" }
        return r
    }
    for i in 9...62 {
        if i >= 23 { s += sched(i, "    ") }
        s += round(i, "    ")
    }
    s += String(format: "    if (((a62 + 0x%08xu) & m1) == 0u) {\n", IV[1])
    s += sched(63, "      ") + round(63, "      ")
    s += String(format: "      if (((a63 + 0x%08xu) & m0) == 0u) {\n", IV[0])
    s += """
            atomic_fetch_min_explicit(out, j, memory_order_relaxed);
          }
        }
      }
    }

    """
    return s
}

let args = CommandLine.arguments
guard args.count == 3, args[1].utf8.count == 64, let bits = Int(args[2]), (1...36).contains(bits) else {
    fatalError("grind <state: 64 hex digits> <bits>")
}
let state = Array(args[1].utf8)
let sw: [UInt32] = (0..<8).map { UInt32(String(decoding: state[8 * $0..<8 * $0 + 8], as: UTF8.self), radix: 16)! }
// the test as masks on the digest's second and first word: the number's top bits are the eighth byte's
let top = ~UInt64(0) << UInt64(64 - bits)
let m1 = UInt32(truncatingIfNeeded: top >> 32).byteSwapped, m0 = UInt32(truncatingIfNeeded: top).byteSwapped

let dev = MTLCreateSystemDefaultDevice()!
let lib = try dev.makeLibrary(source: kernel(), options: nil)
let pipeline = try dev.makeComputePipelineState(function: lib.makeFunction(name: "grind")!)
let queue = dev.makeCommandQueue()!
let out = (0..<2).map { _ in dev.makeBuffer(length: 4, options: .storageModeShared)! }     // two dispatches in flight

func submit(_ start: UInt64) -> MTLCommandBuffer {
    let slot = out[Int(start >> 24) % 2]
    var P = params(sw, n4: UInt32(start >> 32), base: UInt32(truncatingIfNeeded: start), m1: m1, m0: m0)
    slot.contents().storeBytes(of: ~0, as: UInt32.self)                                    // no nonce yet
    let cb = queue.makeCommandBuffer()!
    let enc = cb.makeComputeCommandEncoder()!
    enc.setComputePipelineState(pipeline)
    enc.setBytes(&P, length: 4 * P.count, index: 0)
    enc.setBuffer(slot, offset: 0, index: 1)
    enc.dispatchThreads(MTLSize(width: THREADS, height: 1, depth: 1),
                        threadsPerThreadgroup: MTLSize(width: 256, height: 1, depth: 1))
    enc.endEncoding()
    cb.commit()
    return cb
}

// dispatches are read in order, so the first with a nonce has the smallest
var pending: [(MTLCommandBuffer, UInt64)] = []
var next: UInt64 = 0
while next < 1 << 40 || !pending.isEmpty {
    while pending.count < 2 && next < 1 << 40 {
        pending.append((submit(next), next))
        next += UInt64(THREADS * PER)
    }
    let (cb, start) = pending.removeFirst()
    cb.waitUntilCompleted()
    if let e = cb.error { fatalError("GPU: \(e)") }
    let found = out[Int(start >> 24) % 2].contents().load(as: UInt32.self)
    if found != ~0 { print(start + UInt64(found)); exit(0) }
}
exit(1)
