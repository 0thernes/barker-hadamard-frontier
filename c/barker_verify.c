/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 */
#include "barker_verify.h"
#include <limits.h>

static uint32_t popcount32(uint32_t x) {
    uint32_t c = 0u;
    while (x != 0u) {
        x &= (x - 1u);
        c++;
    }
    return c;
}

static int32_t i32_abs_safe(int32_t x) {
    if (x == INT32_MIN) {
        return INT32_MAX;
    }
    return (x < 0) ? -x : x;
}

int32_t barker_aperiodic_autocorr(const int8_t *seq, size_t n, size_t k) {
    if (k >= n || (n > 0u && seq == NULL)) {
        return 0;
    }
    int32_t s = 0;
    for (size_t i = 0; i < n - k; i++) {
        s += (int32_t)seq[i] * (int32_t)seq[i + k];
    }
    return s;
}

int32_t barker_periodic_autocorr(const int8_t *seq, size_t n, size_t u) {
    if (n == 0u || seq == NULL) {
        return 0;
    }
    int32_t s = 0;
    for (size_t i = 0; i < n; i++) {
        s += (int32_t)seq[i] * (int32_t)seq[(i + u) % n];
    }
    return s;
}

int32_t barker_max_nontrivial_autocorr(const int8_t *seq, size_t n) {
    if (n <= 1u || seq == NULL) {
        return 0;
    }
    int32_t best = 0;
    for (size_t k = 1; k < n; k++) {
        int32_t v = i32_abs_safe(barker_aperiodic_autocorr(seq, n, k));
        if (v > best) {
            best = v;
        }
    }
    return best;
}

bool barker_is_pm_one(const int8_t *seq, size_t n) {
    if (n == 0u) {
        return true;
    }
    if (seq == NULL) {
        return false;
    }
    for (size_t i = 0; i < n; i++) {
        if (seq[i] != 1 && seq[i] != -1) {
            return false;
        }
    }
    return true;
}

bool barker_is_valid_naive(const int8_t *seq, size_t n) {
    return barker_is_pm_one(seq, n) && barker_max_nontrivial_autocorr(seq, n) <= 1;
}

bool barker_is_valid_bits(uint32_t bits, size_t n) {
    if (n == 0u) {
        return true;
    }
    if (n > 31u) {
        return false;
    }
    for (size_t k = 1; k < n; k++) {
        size_t overlap = n - k;
        uint32_t mask = (1u << overlap) - 1u;
        int32_t diffs = (int32_t)popcount32((bits ^ (bits >> k)) & mask);
        int32_t ck = (int32_t)overlap - 2 * diffs;
        if (ck < -1 || ck > 1) {
            return false;
        }
    }
    return true;
}

bool barker_is_circulant_hadamard_naive(const int8_t *seq, size_t n) {
    if (!barker_is_pm_one(seq, n)) {
        return false;
    }
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) {
            int32_t dot = 0;
            for (size_t r = 0; r < n; r++) {
                int8_t a_ri = seq[(i + n - r) % n];
                int8_t a_rj = seq[(j + n - r) % n];
                dot += (int32_t)a_ri * (int32_t)a_rj;
            }
            int32_t expected = (i == j) ? (int32_t)n : 0;
            if (dot != expected) {
                return false;
            }
        }
    }
    return true;
}

bool barker_is_circulant_hadamard_bits(uint32_t bits, size_t n) {
    if (n == 0u) {
        return true;
    }
    if (n > 31u) {
        return false;
    }
    uint32_t mask = (1u << n) - 1u;
    uint32_t b = bits & mask;
    int32_t ones = (int32_t)popcount32(b);
    int32_t sum = 2 * ones - (int32_t)n;
    if (sum * sum != (int32_t)n) {
        return false;
    }
    for (size_t u = 1; u < n; u++) {
        uint32_t rot = ((b >> u) | (b << (n - u))) & mask;
        int32_t diffs = (int32_t)popcount32(b ^ rot);
        int32_t ru = (int32_t)n - 2 * diffs;
        if (ru != 0) {
            return false;
        }
    }
    return true;
}

size_t barker_exhaustive_count(size_t n) {
    if (n == 0u) {
        return 1u;
    }
    if (n > BARKER_MAX_EXHAUSTIVE_N) {
        return 0u;
    }
    if (n == 1u) {
        return 2u;
    }
    uint32_t half = 1u << (n - 1u);
    size_t count = 0u;
    for (uint32_t upper = 0; upper < half; upper++) {
        uint32_t bits = (upper << 1) | 1u;
        if (barker_is_valid_bits(bits, n)) {
            count += 2u;
        }
    }
    return count;
}

size_t barker_exhaustive_ch_count(size_t n) {
    if (n == 0u) {
        return 1u;
    }
    if (n > BARKER_MAX_CH_EXHAUSTIVE_N) {
        return 0u;
    }
    if (n == 1u) {
        return 2u;
    }
    uint32_t half = 1u << (n - 1u);
    size_t count = 0u;
    for (uint32_t upper = 0; upper < half; upper++) {
        uint32_t bits = (upper << 1) | 1u;
        if (barker_is_circulant_hadamard_bits(bits, n)) {
            count += 2u;
        }
    }
    return count;
}

bool barker_verify_odd_laws(const int8_t *seq, size_t n) {
    if (seq == NULL || (n % 2u) != 1u || !barker_is_valid_naive(seq, n)) {
        return false;
    }
    size_t m = (n - 1u) / 2u;
    int32_t alt_m = ((m % 2u) == 0u) ? 1 : -1;
    for (size_t u = 1; u < n; u++) {
        int32_t expected = ((u % 2u) == 1u) ? 0 : alt_m;
        if (barker_aperiodic_autocorr(seq, n, u) != expected) {
            return false;
        }
    }
    for (size_t k = 0; k < n; k++) {
        int32_t expected = (((m + k) % 2u) == 0u) ? 1 : -1;
        if ((int32_t)seq[k] * (int32_t)seq[n - 1u - k] != expected) {
            return false;
        }
    }
    for (size_t k = 1; k < n; k++) {
        if (2u * k + 2u < n) {
            int32_t lhs = (int32_t)seq[k - 1u] * (int32_t)seq[k];
            int32_t rhs = (int32_t)seq[2u * k - 1u] * (int32_t)seq[2u * k];
            if (lhs != rhs) {
                return false;
            }
        }
    }
    return true;
}

bool barker_verify_even_coset_balance(const int8_t *seq, size_t n) {
    if ((n > 0u && seq == NULL) || (n % 2u) != 0u || !barker_is_circulant_hadamard_naive(seq, n)) {
        return false;
    }
    int32_t alt_sum = 0;
    int32_t s_even = 0;
    int32_t s_odd = 0;
    for (size_t i = 0; i < n; i++) {
        int32_t v = (int32_t)seq[i];
        if ((i % 2u) == 0u) {
            alt_sum += v;
            s_even += v;
        } else {
            alt_sum -= v;
            s_odd += v;
        }
    }
    return (alt_sum * alt_sum == (int32_t)n) &&
           (s_even * s_odd == 0) &&
           (s_even * s_even + s_odd * s_odd == (int32_t)n);
}

bool barker_verify_quotient_folding(const int8_t *seq, size_t n, size_t d) {
    if (d == 0u || d > 64u || (n % d) != 0u || !barker_is_circulant_hadamard_naive(seq, n)) {
        return false;
    }
    size_t m = n / d;
    int32_t c[64] = {0};
    for (size_t r = 0; r < d; r++) {
        int32_t acc = 0;
        for (size_t q = 0; q < m; q++) {
            acc += (int32_t)seq[q * d + r];
        }
        c[r] = acc;
    }
    for (size_t s = 0; s < d; s++) {
        int32_t corr = 0;
        for (size_t r = 0; r < d; r++) {
            corr += c[r] * c[(r + s) % d];
        }
        int32_t expected = (s == 0u) ? (int32_t)n : 0;
        if (corr != expected) {
            return false;
        }
    }
    return true;
}
