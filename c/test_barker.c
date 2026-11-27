/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Unit, negative, NULL-safety, n=0, T1g quotient-folding, and cross-check test suite
 * for the strict ISO C11 verifier.
 */
#include "barker_verify.h"
#include <assert.h>
#include <stdio.h>

static void bits_to_arr(uint32_t bits, size_t n, int8_t *out) {
    for (size_t i = 0; i < n; i++) {
        out[i] = ((bits >> i) & 1u) ? 1 : -1;
    }
}

int main(void) {
    static const int8_t b1[1]   = {1};
    static const int8_t b2[2]   = {1, 1};
    static const int8_t b3[3]   = {1, 1, -1};
    static const int8_t b4[4]   = {1, 1, 1, -1};
    static const int8_t b5[5]   = {1, 1, 1, -1, 1};
    static const int8_t b7[7]   = {1, 1, 1, -1, -1, 1, -1};
    static const int8_t b11[11] = {1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1};
    static const int8_t b13[13] = {1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1};
    static const int8_t bad4[4] = {1, 1, 1, 1};
    static const int8_t bad3[3] = {1, -1, 1};
    static const int8_t badz[3] = {1, 0, -1};
    static const int8_t sharp15[15] = {1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1};

    /* n=0 empty-sequence alignment with Lean / Rust / Python + NULL pointer safety */
    assert(barker_is_valid_naive(NULL, 0u));
    assert(barker_is_valid_bits(0u, 0u));
    assert(barker_is_circulant_hadamard_naive(NULL, 0u));
    assert(barker_is_circulant_hadamard_bits(0u, 0u));
    assert(barker_exhaustive_count(0u) == 1u);
    assert(barker_exhaustive_ch_count(0u) == 1u);
    assert(!barker_is_pm_one(NULL, 4u));
    assert(!barker_is_valid_naive(NULL, 4u));
    assert(!barker_is_circulant_hadamard_naive(NULL, 4u));
    assert(!barker_verify_odd_laws(NULL, 3u));
    assert(!barker_verify_even_coset_balance(NULL, 4u));
    assert(!barker_verify_quotient_folding(NULL, 4u, 2u));

    assert(barker_is_valid_naive(b1, 1u) && barker_verify_odd_laws(b1, 1u));
    assert(barker_verify_quotient_folding(b1, 1u, 1u));
    assert(barker_is_valid_naive(b2, 2u));
    assert(barker_is_valid_naive(b3, 3u) && barker_verify_odd_laws(b3, 3u));
    assert(barker_is_valid_naive(b4, 4u) && barker_is_circulant_hadamard_naive(b4, 4u));
    assert(barker_verify_even_coset_balance(b4, 4u));
    assert(barker_verify_quotient_folding(b4, 4u, 1u));
    assert(barker_verify_quotient_folding(b4, 4u, 2u));
    assert(barker_verify_quotient_folding(b4, 4u, 4u));
    assert(!barker_verify_quotient_folding(b4, 4u, 3u));
    assert(!barker_verify_quotient_folding(b4, 4u, 0u));
    assert(barker_is_valid_naive(b5, 5u) && barker_verify_odd_laws(b5, 5u));
    assert(barker_is_valid_naive(b7, 7u) && barker_verify_odd_laws(b7, 7u));
    assert(barker_is_valid_naive(b11, 11u) && barker_verify_odd_laws(b11, 11u));
    assert(barker_is_valid_naive(b13, 13u) && barker_verify_odd_laws(b13, 13u));

    /* Negative boundary checks */
    assert(!barker_is_valid_naive(bad4, 4u));
    assert(barker_aperiodic_autocorr(bad4, 4u, 1u) == 3);
    assert(!barker_is_valid_naive(bad3, 3u));
    assert(barker_aperiodic_autocorr(bad3, 3u, 1u) == -2);
    assert(!barker_is_valid_naive(badz, 3u));
    assert(barker_max_nontrivial_autocorr(sharp15, 15u) == 2);
    assert(!barker_is_valid_naive(sharp15, 15u));

    /* Exhaustive bit-packed vs naive differential agreement for n=1..12 */
    int8_t buf[16];
    for (size_t n = 1u; n <= 12u; n++) {
        uint32_t space = 1u << n;
        for (uint32_t bits = 0u; bits < space; bits++) {
            bits_to_arr(bits, n, buf);
            assert(barker_is_valid_bits(bits, n) == barker_is_valid_naive(buf, n));
            assert(barker_is_circulant_hadamard_bits(bits, n) ==
                   barker_is_circulant_hadamard_naive(buf, n));
        }
    }

    /* Exhaustive counts n=0..16 */
    static const size_t exp_b[17] = {1u, 2u, 4u, 4u, 8u, 4u, 0u, 4u, 0u, 0u, 0u, 4u, 0u, 4u, 0u, 0u, 0u};
    for (size_t n = 0u; n <= 16u; n++) {
        assert(barker_exhaustive_count(n) == exp_b[n]);
        size_t ch_exp = (n == 0u) ? 1u : ((n == 1u) ? 2u : ((n == 4u) ? 8u : 0u));
        assert(barker_exhaustive_ch_count(n) == ch_exp);
    }

    printf("test_barker (ISO C11): ALL ASSERTIONS PASSED.\n");
    return 0;
}
