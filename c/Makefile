# SPDX-License-Identifier: Apache-2.0
# Strict ISO C11 Makefile with -Werror, ASan+UBSan, and 100k fuzzing (Build Standard B15/B16)

CC ?= cc
CFLAGS = -std=c11 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow
SAN_FLAGS = -std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow -fsanitize=address,undefined -fno-omit-frame-pointer

BUILD = build

.PHONY: all test sanitize fuzz libfuzzer clean

all: $(BUILD)/barker_cli

$(BUILD):
	mkdir -p $(BUILD)

$(BUILD)/barker_cli: $(BUILD) barker_verify.c barker_cli.c barker_verify.h
	$(CC) $(CFLAGS) barker_verify.c barker_cli.c -o $(BUILD)/barker_cli

$(BUILD)/test_barker: $(BUILD) barker_verify.c test_barker.c barker_verify.h
	$(CC) $(CFLAGS) barker_verify.c test_barker.c -o $(BUILD)/test_barker

$(BUILD)/fuzz_barker: $(BUILD) barker_verify.c fuzz_barker.c barker_verify.h
	$(CC) $(CFLAGS) barker_verify.c fuzz_barker.c -o $(BUILD)/fuzz_barker

test: $(BUILD)/test_barker $(BUILD)/barker_cli
	./$(BUILD)/test_barker
	./$(BUILD)/barker_cli --verify-all

sanitize: $(BUILD) barker_verify.c test_barker.c fuzz_barker.c barker_verify.h
	$(CC) $(SAN_FLAGS) barker_verify.c test_barker.c -o $(BUILD)/test_barker_san
	$(CC) $(SAN_FLAGS) barker_verify.c fuzz_barker.c -o $(BUILD)/fuzz_barker_san
	./$(BUILD)/test_barker_san
	./$(BUILD)/fuzz_barker_san 25000

fuzz: $(BUILD)/fuzz_barker
	./$(BUILD)/fuzz_barker 100000

libfuzzer: $(BUILD) barker_verify.c fuzz_barker.c barker_verify.h
	clang -std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow -fsanitize=fuzzer,address,undefined -DFUZZ_LIBFUZZER barker_verify.c fuzz_barker.c -o $(BUILD)/fuzz_barker_libfuzzer

clean:
	rm -rf $(BUILD)
