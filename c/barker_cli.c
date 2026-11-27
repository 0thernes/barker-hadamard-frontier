/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 */
#include "barker_verify.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    size_t max_barker = 20;
    size_t max_ch = 18;
    bool json_mode = false;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--json") == 0) {
            json_mode = true;
        } else if (strcmp(argv[i], "--verify-all") == 0) {
            max_barker = 22;
            max_ch = 20;
        } else if (strcmp(argv[i], "--max-barker-n") == 0 && i + 1 < argc) {
            max_barker = (size_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--max-ch-n") == 0 && i + 1 < argc) {
            max_ch = (size_t)strtoul(argv[++i], NULL, 10);
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

    size_t bcounts[32] = {0};
    size_t ccounts[32] = {0};
    for (size_t n = 1; n <= max_barker; n++) {
        bcounts[n] = barker_exhaustive_count(n);
    }
    for (size_t n = 1; n <= max_ch; n++) {
        ccounts[n] = barker_exhaustive_ch_count(n);
    }

    static const int8_t sharp15[15] = {1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1};
    int32_t sharp_max = barker_max_nontrivial_autocorr(sharp15, 15);
    if (sharp_max != 2 || barker_is_valid_naive(sharp15, 15)) {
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
        for (size_t n = 1; n <= max_barker; n++) {
            if (n > 1) printf(", ");
            printf("\"%zu\": %zu", n, bcounts[n]);
        }
        printf("},\n");
        printf("  \"ch_counts\": {");
        for (size_t n = 1; n <= max_ch; n++) {
            if (n > 1) printf(", ");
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
