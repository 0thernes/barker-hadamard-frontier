// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
#![forbid(unsafe_code)]

//! Zero-dependency exact integer verifier for Barker sequences and integer
//! Circulant Hadamard matrices (`barker-hadamard-frontier`).

pub const CANONICAL_WITNESSES: &[(usize, &[i8])] = &[
    (1, &[1]),
    (2, &[1, 1]),
    (3, &[1, 1, -1]),
    (4, &[1, 1, 1, -1]),
    (5, &[1, 1, 1, -1, 1]),
    (7, &[1, 1, 1, -1, -1, 1, -1]),
    (11, &[1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1]),
    (13, &[1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1]),
];

pub const SHARPNESS_BOUND2_SEQ15: &[i8] = &[
    1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1,
];

/// Exact naive aperiodic autocorrelation C_k(a) = sum_{i=0}^{n-1-k} a_i a_{i+k}.
pub fn aperiodic_autocorr_naive(seq: &[i8], k: usize) -> i32 {
    let n = seq.len();
    if k >= n {
        return 0;
    }
    let mut s: i32 = 0;
    for i in 0..(n - k) {
        s += i32::from(seq[i]) * i32::from(seq[i + k]);
    }
    s
}

/// Exact periodic autocorrelation R_u(a) = sum_{i=0}^{n-1} a_i a_{(i+u) mod n}.
pub fn periodic_autocorr(seq: &[i8], u: usize) -> i32 {
    let n = seq.len();
    if n == 0 {
        return 0;
    }
    let mut s: i32 = 0;
    for i in 0..n {
        s += i32::from(seq[i]) * i32::from(seq[(i + u) % n]);
    }
    s
}

/// Returns true iff every entry is +1 or -1.
pub fn is_pm_one(seq: &[i8]) -> bool {
    seq.iter().all(|&x| x == 1 || x == -1)
}

/// Returns max_{0 < k < n} |C_k(a)| (or 0 if n <= 1).
pub fn max_nontrivial_autocorr(seq: &[i8]) -> i32 {
    let n = seq.len();
    if n <= 1 {
        return 0;
    }
    let mut best = 0i32;
    for k in 1..n {
        let v = aperiodic_autocorr_naive(seq, k).abs();
        if v > best {
            best = v;
        }
    }
    best
}

/// Naive Barker sequence predicate.
pub fn is_barker_naive(seq: &[i8]) -> bool {
    is_pm_one(seq) && max_nontrivial_autocorr(seq) <= 1
}

/// Bit-packed exact Barker check for 1 <= n <= 31 (bit i == 1 means +1, 0 means -1).
#[inline]
pub fn is_barker_bits(bits: u32, n: usize) -> bool {
    debug_assert!((1..=31).contains(&n));
    for k in 1..n {
        let overlap = n - k;
        let mask = (1u32 << overlap) - 1;
        let diffs = ((bits ^ (bits >> k)) & mask).count_ones() as i32;
        let ck = (overlap as i32) - 2 * diffs;
        if !(-1..=1).contains(&ck) {
            return false;
        }
    }
    true
}

/// Decode bit-packed sequence of length n into Vec<i8> (+1/-1).
pub fn bits_to_seq(bits: u32, n: usize) -> Vec<i8> {
    (0..n)
        .map(|i| if ((bits >> i) & 1) != 0 { 1i8 } else { -1i8 })
        .collect()
}

/// Encode +1/-1 slice into bit-packed u32 (len <= 31).
pub fn seq_to_bits(seq: &[i8]) -> u32 {
    assert!(seq.len() <= 31 && is_pm_one(seq));
    let mut bits = 0u32;
    for (i, &v) in seq.iter().enumerate() {
        if v == 1 {
            bits |= 1u32 << i;
        }
    }
    bits
}

/// Exact integer Circulant Hadamard matrix check: M^T M = n I where M_{i,j} = a[(j - i) mod n].
pub fn is_int_circulant_hadamard(seq: &[i8]) -> bool {
    let n = seq.len();
    if !is_pm_one(seq) {
        return false;
    }
    for i in 0..n {
        for j in 0..n {
            let mut dot: i32 = 0;
            for r in 0..n {
                let a_ri = seq[(i + n - r) % n];
                let a_rj = seq[(j + n - r) % n];
                dot += i32::from(a_ri) * i32::from(a_rj);
            }
            let expected = if i == j { n as i32 } else { 0 };
            if dot != expected {
                return false;
            }
        }
    }
    true
}

/// Fast bit-packed periodic autocorrelation check for Circulant Hadamard (1 <= n <= 31).
/// Equivalent to M^T M = n I (proved in Lean `circulant_gram_eq_periodic`).
#[inline]
pub fn is_circulant_hadamard_bits(bits: u32, n: usize) -> bool {
    debug_assert!((1..=31).contains(&n));
    let mask = (1u32 << n) - 1;
    let b = bits & mask;
    // Necessary square-sum filter (T1d): (sum a_i)^2 == n
    let ones = b.count_ones() as i32;
    let sum = 2 * ones - (n as i32);
    if sum * sum != n as i32 {
        return false;
    }
    for u in 1..n {
        let rot = ((b >> u) | (b << (n - u))) & mask;
        let diffs = (b ^ rot).count_ones() as i32;
        let ru = (n as i32) - 2 * diffs;
        if ru != 0 {
            return false;
        }
    }
    true
}

/// Exhaustively count all Barker sequences of length n (0 <= n <= 28) using bit-packed
/// arithmetic; returns (total_count, all_sequences_if_small).
pub fn exhaustive_barker_count(n: usize) -> (usize, Vec<Vec<i8>>) {
    assert!(n <= 28);
    if n == 0 {
        return (1, vec![vec![]]);
    }
    if n == 1 {
        return (2, vec![vec![-1], vec![1]]);
    }
    // Fix bit 0 = 1 (a[0] = +1) by exact global negation symmetry a <-> -a,
    // and double the verified count.
    let half_space: u32 = 1u32 << (n - 1);
    let mut seqs: Vec<Vec<i8>> = Vec::new();
    for upper in 0..half_space {
        let bits = (upper << 1) | 1u32;
        if is_barker_bits(bits, n) {
            let s = bits_to_seq(bits, n);
            debug_assert!(is_barker_naive(&s));
            let neg: Vec<i8> = s.iter().map(|&x| -x).collect();
            seqs.push(s);
            seqs.push(neg);
        }
    }
    seqs.sort();
    let count = seqs.len();
    (count, seqs)
}

/// Exhaustively count all integer Circulant Hadamard generators of order n (0 <= n <= 24).
pub fn exhaustive_circulant_hadamard_count(n: usize) -> usize {
    assert!(n <= 24);
    if n == 0 {
        return 1;
    }
    if n == 1 {
        return 2;
    }
    // Check perfect square necessary condition via integer sqrt (no floats);
    // still scan all 2^(n-1) bitstrings directly for n <= 20 to verify zero false skips.
    let half_space: u32 = 1u32 << (n - 1);
    let mut count = 0usize;
    for upper in 0..half_space {
        let bits = (upper << 1) | 1u32;
        if is_circulant_hadamard_bits(bits, n) {
            let s = bits_to_seq(bits, n);
            assert!(is_int_circulant_hadamard(&s));
            count += 2;
        }
    }
    count
}

/// Verify T2a, T2b, T2c on an odd-length Barker sequence.
pub fn verify_odd_laws(seq: &[i8]) {
    let n = seq.len();
    assert!(n % 2 == 1 && is_barker_naive(seq));
    let m = (n - 1) / 2;
    let alt_m: i32 = if m.is_multiple_of(2) { 1 } else { -1 };
    for u in 1..n {
        let expected = if u % 2 == 1 { 0 } else { alt_m };
        assert_eq!(aperiodic_autocorr_naive(seq, u), expected);
    }
    for k in 0..n {
        let expected_skew = if (m + k).is_multiple_of(2) { 1 } else { -1 };
        assert_eq!(i32::from(seq[k]) * i32::from(seq[n - 1 - k]), expected_skew);
    }
    for k in 1..n {
        if 2 * k + 2 < n {
            assert_eq!(
                i32::from(seq[k - 1]) * i32::from(seq[k]),
                i32::from(seq[2 * k - 1]) * i32::from(seq[2 * k])
            );
        }
    }
}

/// Verify T1f even-order Circulant Hadamard 2-coset balance law.
pub fn verify_even_coset_balance(seq: &[i8]) {
    let n = seq.len();
    assert!(n.is_multiple_of(2) && is_int_circulant_hadamard(seq));
    let mut alt_sum: i32 = 0;
    let mut s_even: i32 = 0;
    let mut s_odd: i32 = 0;
    for (i, &v) in seq.iter().enumerate() {
        let vi = i32::from(v);
        if i % 2 == 0 {
            alt_sum += vi;
            s_even += vi;
        } else {
            alt_sum -= vi;
            s_odd += vi;
        }
    }
    assert_eq!(alt_sum * alt_sum, n as i32);
    assert_eq!(s_even * s_odd, 0);
    assert_eq!(s_even * s_even + s_odd * s_odd, n as i32);
}

/// Verify T1g general quotient folding law for every divisor d | n (d > 0).
pub fn verify_quotient_folding(seq: &[i8], d: usize) {
    let n = seq.len();
    assert!(d > 0 && n.is_multiple_of(d) && is_int_circulant_hadamard(seq));
    let m = n / d;
    let mut cosets: Vec<i32> = vec![0; d];
    for r in 0..d {
        let mut acc = 0i32;
        for q in 0..m {
            acc += i32::from(seq[q * d + r]);
        }
        cosets[r] = acc;
    }
    for s in 0..d {
        let mut corr = 0i32;
        for r in 0..d {
            corr += cosets[r] * cosets[(r + s) % d];
        }
        let expected = if s == 0 { n as i32 } else { 0 };
        assert_eq!(corr, expected);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_canonical_witnesses_and_laws() {
        assert_eq!(CANONICAL_WITNESSES.len(), 8);
        for &(n, seq) in CANONICAL_WITNESSES {
            assert_eq!(seq.len(), n);
            assert!(is_barker_naive(seq));
            assert!(is_barker_bits(seq_to_bits(seq), n));
            for u in 0..=n {
                assert_eq!((periodic_autocorr(seq, u) - n as i32).rem_euclid(4), 0);
            }
            if n % 2 == 1 {
                verify_odd_laws(seq);
            } else if n > 2 {
                assert!(is_int_circulant_hadamard(seq));
                verify_even_coset_balance(seq);
                for d in [1usize, 2, 4] {
                    verify_quotient_folding(seq, d);
                }
            }
        }
        // Empty sequence n=0 alignment across Lean / Rust / C11 / Python
        assert!(is_barker_naive(&[]));
        assert!(is_int_circulant_hadamard(&[]));
        assert_eq!(exhaustive_barker_count(0).0, 1);
        assert_eq!(exhaustive_circulant_hadamard_count(0), 1);
    }

    #[test]
    fn test_bitpacked_matches_naive_exhaustively_up_to_12() {
        for n in 1..=12 {
            let space = 1u32 << n;
            for bits in 0..space {
                let seq = bits_to_seq(bits, n);
                assert_eq!(is_barker_bits(bits, n), is_barker_naive(&seq));
                assert_eq!(is_circulant_hadamard_bits(bits, n), is_int_circulant_hadamard(&seq));
            }
        }
    }

    #[test]
    fn test_exhaustive_barker_counts_up_to_18() {
        let expected: &[(usize, usize)] = &[
            (1, 2), (2, 4), (3, 4), (4, 8), (5, 4), (6, 0),
            (7, 4), (8, 0), (9, 0), (10, 0), (11, 4), (12, 0),
            (13, 4), (14, 0), (15, 0), (16, 0), (17, 0), (18, 0),
        ];
        for &(n, exp) in expected {
            let (cnt, seqs) = exhaustive_barker_count(n);
            assert_eq!(cnt, exp, "mismatch at n={n}");
            if n % 2 == 1 {
                for s in &seqs {
                    verify_odd_laws(s);
                }
            }
        }
    }

    #[test]
    fn test_exhaustive_circulant_hadamard_up_to_16() {
        // Only n=1 (2 matrices) and n=4 (8 matrices) exist up to n=16; n=16 has 0!
        for n in 1..=16 {
            let cnt = exhaustive_circulant_hadamard_count(n);
            let exp = match n {
                1 => 2,
                4 => 8,
                _ => 0,
            };
            assert_eq!(cnt, exp, "CH mismatch at n={n}");
        }
    }

    #[test]
    fn test_sharpness_and_negative_boundaries() {
        assert!(!is_barker_naive(&[1, 1, 1, 1]));
        assert_eq!(aperiodic_autocorr_naive(&[1, 1, 1, 1], 1), 3);
        assert!(!is_barker_naive(&[1, 0, -1]));
        assert_eq!(SHARPNESS_BOUND2_SEQ15.len(), 15);
        assert_eq!(max_nontrivial_autocorr(SHARPNESS_BOUND2_SEQ15), 2);
        assert!(!is_barker_naive(SHARPNESS_BOUND2_SEQ15));
    }
}
