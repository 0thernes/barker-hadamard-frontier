/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Deterministic 100,000-iteration fuzz & metamorphic invariant harness (ISO C11).
 * Supports standalone CLI fuzzing and optional libFuzzer (-DFUZZ_LIBFUZZER).
 */
#include "barker_verify.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static void check_invariants(uint32_t bits, size_t n) {
    int8_t seq[32];
    int8_t neg[32];
    int8_t alt[32];
    int8_t rev[32];
    int32_t total = 0;

    for (size_t i = 0; i < n; i++) {
        seq[i] = ((bits >> i) & 1u) ? 1 : -1;
        neg[i] = (int8_t)(-seq[i]);
        alt[i] = ((i % 2) == 0) ? seq[i] : (int8_t)(-seq[i]);
        rev[n - 1 - i] = seq[i];
        total += (int32_t)seq[i];
    }

    /* Bit-packed vs naive equivalence */
    bool bv = barker_is_valid_bits(bits, n);
    bool nv = barker_is_valid_naive(seq, n);
    assert(bv == nv);

    /* Metamorphic invariance under negation, alternating flip, and reversal */
    assert(barker_is_valid_naive(neg, n) == nv);
    assert(barker_is_valid_naive(alt, n) == nv);
    assert(barker_is_valid_naive(rev, n) == nv);

    /* T1a periodic mod-4 congruence and double-sum square identity */
    int32_t sum_r = 0;
    for (size_t u = 0; u < n; u++) {
        int32_t ru = barker_periodic_autocorr(seq, n, u);
        int32_t split = barker_aperiodic_autocorr(seq, n, u) +
                        barker_aperiodic_autocorr(seq, n, n - u);
        assert(ru == split);
        int32_t diff = ru - (int32_t)n;
        assert((diff % 4) == 0);
        sum_r += ru;
    }
    assert(sum_r == total * total);

    /* Circulant Hadamard bit-packed vs naive for n <= 16 */
    if (n <= 16) {
        assert(barker_is_circulant_hadamard_bits(bits, n) ==
               barker_is_circulant_hadamard_naive(seq, n));
    }
}

#ifdef FUZZ_LIBFUZZER
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 5) return 0;
    size_t n = 1u + ((size_t)data[0] % 24u);
    uint32_t bits = (uint32_t)data[1] | ((uint32_t)data[2] << 8) |
                    ((uint32_t)data[3] << 16) | ((uint32_t)data[4] << 24);
    check_invariants(bits, n);
    return 0;
}
#else
int main(int argc, char **argv) {
    uint64_t iters = 100000ULL;
    if (argc >= 2) {
        iters = strtoull(argv[1], NULL, 10);
    }
    uint64_t rng = 0x20261126B48CED71ULL;
    for (uint64_t i = 0; i < iters; i++) {
        uint64_t r = xorshift64(&rng);
        size_t n = 1u + (size_t)(r % 24u);
        uint32_t bits = (uint32_t)(r >> 16);
        check_invariants(bits, n);
    }
    printf("fuzz_barker (ISO C11): %llu iterations PASSED (0 invariant violations).\n",
           (unsigned long long)iters);
    return 0;
}
#endif
