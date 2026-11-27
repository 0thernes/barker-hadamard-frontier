/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 */
#include "barker_verify.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static bool parse_bounded_size(const char *arg, size_t max_val, size_t *out) {
    if (arg == NULL || arg[0] == '\0' || arg[0] == '-') {
        return false;
    }
    errno = 0;
    char *endptr = NULL;
    unsigned long val = strtoul(arg, &endptr, 10);
    if (errno != 0 || endptr == arg || *endptr != '\0' || val > (unsigned long)max_val) {
        return false;
    }
    *out = (size_t)val;
    return true;
}

int main(int argc, char **argv) {
    size_t max_barker = 20u;
    size_t max_ch = 18u;
    bool json_mode = false;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--json") == 0) {
            json_mode = true;
        } else if (strcmp(argv[i], "--verify-all") == 0) {
            max_barker = 22u;
            max_ch = 20u;
        } else if (strcmp(argv[i], "--max-barker-n") == 0) {
            if (i + 1 >= argc || !parse_bounded_size(argv[++i], BARKER_MAX_EXHAUSTIVE_N, &max_barker)) {
                fprintf(stderr, "Invalid --max-barker-n (expected 0..%u)\n", BARKER_MAX_EXHAUSTIVE_N);
                return 2;
            }
        } else if (strcmp(argv[i], "--max-ch-n") == 0) {
            if (i + 1 >= argc || !parse_bounded_size(argv[++i], BARKER_MAX_CH_EXHAUSTIVE_N, &max_ch)) {
                fprintf(stderr, "Invalid --max-ch-n (expected 0..%u)\n", BARKER_MAX_CH_EXHAUSTIVE_N);
                return 2;
            }
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

    size_t bcounts[BARKER_MAX_EXHAUSTIVE_N + 1u] = {0};
    size_t ccounts[BARKER_MAX_CH_EXHAUSTIVE_N + 1u] = {0};
    for (size_t n = 1u; n <= max_barker; n++) {
        bcounts[n] = barker_exhaustive_count(n);
    }
    for (size_t n = 1u; n <= max_ch; n++) {
        ccounts[n] = barker_exhaustive_ch_count(n);
    }

    static const int8_t sharp15[15] = {1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1};
    int32_t sharp_max = barker_max_nontrivial_autocorr(sharp15, 15u);
    if (sharp_max != 2 || barker_is_valid_naive(sharp15, 15u)) {
        fprintf(stderr, "FAIL: sharpness15 check failed\n");
        return 1;
    }

    if (json_mode) {
        printf("{\n");
        printf("  \"engine\": \"iso-c11-strict\",\n");
        printf("  \"max_barker_n\": %zu,\n", max_barker);
        printf("  \"max_ch_n\": %zu,\n", max_ch);
        printf("  \"sharpness_seq15_max_autocorr\": %d,\n", sharp_max);
        printf("  \"barker_counts\": {");
        for (size_t n = 1u; n <= max_barker; n++) {
            if (n > 1u) printf(", ");
            printf("\"%zu\": %zu", n, bcounts[n]);
        }
        printf("},\n");
        printf("  \"ch_counts\": {");
        for (size_t n = 1u; n <= max_ch; n++) {
            if (n > 1u) printf(", ");
            printf("\"%zu\": %zu", n, ccounts[n]);
        }
        printf("}\n");
        printf("}\n");
    } else {
        printf("ISO C11 verifier PASS: Barker n=1..%zu, CH n=1..%zu, sharpness15_max=%d\n",
               max_barker, max_ch, sharp_max);
    }
    return 0;
}
