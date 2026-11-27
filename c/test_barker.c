/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Unit, negative, and cross-check test suite for strict ISO C11 verifier.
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
    static const int8_t badz[3] = {1, 0, -1};
    static const int8_t sharp15[15] = {1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1};

    assert(barker_is_valid_naive(b1, 1) && barker_verify_odd_laws(b1, 1));
    assert(barker_is_valid_naive(b2, 2));
    assert(barker_is_valid_naive(b3, 3) && barker_verify_odd_laws(b3, 3));
    assert(barker_is_valid_naive(b4, 4) && barker_is_circulant_hadamard_naive(b4, 4));
    assert(barker_verify_even_coset_balance(b4, 4));
    assert(barker_is_valid_naive(b5, 5) && barker_verify_odd_laws(b5, 5));
    assert(barker_is_valid_naive(b7, 7) && barker_verify_odd_laws(b7, 7));
    assert(barker_is_valid_naive(b11, 11) && barker_verify_odd_laws(b11, 11));
    assert(barker_is_valid_naive(b13, 13) && barker_verify_odd_laws(b13, 13));

    /* Negative boundary checks */
    assert(!barker_is_valid_naive(bad4, 4));
    assert(barker_aperiodic_autocorr(bad4, 4, 1) == 3);
    assert(!barker_is_valid_naive(badz, 3));
    assert(barker_max_nontrivial_autocorr(sharp15, 15) == 2);
    assert(!barker_is_valid_naive(sharp15, 15));

    /* Exhaustive bit-packed vs naive differential agreement for n=1..12 */
    int8_t buf[16];
    for (size_t n = 1; n <= 12; n++) {
        uint32_t space = 1u << n;
        for (uint32_t bits = 0; bits < space; bits++) {
            bits_to_arr(bits, n, buf);
            assert(barker_is_valid_bits(bits, n) == barker_is_valid_naive(buf, n));
            assert(barker_is_circulant_hadamard_bits(bits, n) ==
                   barker_is_circulant_hadamard_naive(buf, n));
        }
    }

    /* Exhaustive counts n=1..16 */
    static const size_t exp_b[17] = {0, 2, 4, 4, 8, 4, 0, 4, 0, 0, 0, 4, 0, 4, 0, 0, 0};
    for (size_t n = 1; n <= 16; n++) {
        assert(barker_exhaustive_count(n) == exp_b[n]);
        size_t ch_exp = (n == 1) ? 2 : ((n == 4) ? 8 : 0);
        assert(barker_exhaustive_ch_count(n) == ch_exp);
    }

    printf("test_barker (ISO C11): ALL ASSERTIONS PASSED.\n");
    return 0;
}
