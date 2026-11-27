/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Strict ISO C11 independent verifier for Barker sequences and integer
 * Circulant Hadamard matrices (zero external libraries, pure integer math).
 */
#ifndef BARKER_VERIFY_H
#define BARKER_VERIFY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define BARKER_MAX_EXHAUSTIVE_N 28u
#define BARKER_MAX_CH_EXHAUSTIVE_N 24u

int32_t barker_aperiodic_autocorr(const int8_t *seq, size_t n, size_t k);
int32_t barker_periodic_autocorr(const int8_t *seq, size_t n, size_t u);
int32_t barker_max_nontrivial_autocorr(const int8_t *seq, size_t n);
bool barker_is_pm_one(const int8_t *seq, size_t n);
bool barker_is_valid_naive(const int8_t *seq, size_t n);
bool barker_is_valid_bits(uint32_t bits, size_t n);
bool barker_is_circulant_hadamard_naive(const int8_t *seq, size_t n);
bool barker_is_circulant_hadamard_bits(uint32_t bits, size_t n);
size_t barker_exhaustive_count(size_t n);
size_t barker_exhaustive_ch_count(size_t n);
bool barker_verify_odd_laws(const int8_t *seq, size_t n);
bool barker_verify_even_coset_balance(const int8_t *seq, size_t n);
bool barker_verify_quotient_folding(const int8_t *seq, size_t n, size_t d);

#endif /* BARKER_VERIFY_H */
