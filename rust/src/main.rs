// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
#![forbid(unsafe_code)]

use barker_hadamard_verifier::{
    aperiodic_autocorr_naive, exhaustive_barker_count, exhaustive_circulant_hadamard_count,
    is_barker_naive, max_nontrivial_autocorr, periodic_autocorr, verify_even_coset_balance,
    verify_odd_laws, CANONICAL_WITNESSES, SHARPNESS_BOUND2_SEQ15,
};
use std::env;

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut max_barker_n: usize = 24;
    let mut max_ch_n: usize = 20;
    let mut json_mode = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--max-barker-n" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing value for --max-barker-n (expected 0..=28)");
                    std::process::exit(2);
                }
                match args[i].parse::<usize>() {
                    Ok(v) if v <= 28 => max_barker_n = v,
                    _ => {
                        eprintln!("Invalid --max-barker-n: {} (expected 0..=28)", args[i]);
                        std::process::exit(2);
                    }
                }
            }
            "--max-ch-n" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing value for --max-ch-n (expected 0..=24)");
                    std::process::exit(2);
                }
                match args[i].parse::<usize>() {
                    Ok(v) if v <= 24 => max_ch_n = v,
                    _ => {
                        eprintln!("Invalid --max-ch-n: {} (expected 0..=24)", args[i]);
                        std::process::exit(2);
                    }
                }
            }
            "--json" => json_mode = true,
            "--verify-all" => {
                max_barker_n = 24;
                max_ch_n = 20;
            }
            other => {
                eprintln!("Unknown argument: {other}");
                std::process::exit(2);
            }
        }
        i += 1;
    }

    let mut barker_counts: Vec<(usize, usize)> = Vec::new();
    let mut valid_barker_lengths: Vec<usize> = Vec::new();
    let mut odd_verified: usize = 0;

    for n in 1..=max_barker_n {
        let (cnt, seqs) = exhaustive_barker_count(n);
        barker_counts.push((n, cnt));
        if cnt > 0 {
            valid_barker_lengths.push(n);
        }
        for s in &seqs {
            for u in 0..=n {
                assert_eq!((periodic_autocorr(s, u) - n as i32).rem_euclid(4), 0);
            }
            if n % 2 == 1 {
                verify_odd_laws(s);
                odd_verified += 1;
            } else if n > 2 {
                verify_even_coset_balance(s);
            }
        }
    }

    let mut ch_counts: Vec<(usize, usize)> = Vec::new();
    let mut valid_ch_orders: Vec<usize> = Vec::new();
    for n in 1..=max_ch_n {
        let cnt = exhaustive_circulant_hadamard_count(n);
        ch_counts.push((n, cnt));
        if cnt > 0 {
            valid_ch_orders.push(n);
        }
    }

    // Verify canonical witnesses and sharpness
    for &(n, seq) in CANONICAL_WITNESSES {
        assert_eq!(seq.len(), n);
        assert!(is_barker_naive(seq));
    }
    let sharp_max = max_nontrivial_autocorr(SHARPNESS_BOUND2_SEQ15);
    assert_eq!(sharp_max, 2);
    assert!(!is_barker_naive(SHARPNESS_BOUND2_SEQ15));
    let const4_c1 = aperiodic_autocorr_naive(&[1, 1, 1, 1], 1);
    assert_eq!(const4_c1, 3);

    if json_mode {
        println!("{{");
        println!("  \"engine\": \"rust-stdlib-forbid-unsafe\",");
        println!("  \"max_barker_n\": {max_barker_n},");
        println!("  \"max_ch_n\": {max_ch_n},");
        println!("  \"valid_barker_lengths\": {:?},", valid_barker_lengths);
        println!("  \"valid_ch_orders\": {:?},", valid_ch_orders);
        println!("  \"odd_laws_verified_count\": {odd_verified},");
        println!("  \"sharpness_seq15_max_autocorr\": {sharp_max},");
        println!("  \"constant_four_c1\": {const4_c1},");
        print!("  \"barker_counts\": {{");
        for (idx, (n, c)) in barker_counts.iter().enumerate() {
            if idx > 0 {
                print!(", ");
            }
            print!("\"{n}\": {c}");
        }
        println!("}},");
        print!("  \"ch_counts\": {{");
        for (idx, (n, c)) in ch_counts.iter().enumerate() {
            if idx > 0 {
                print!(", ");
            }
            print!("\"{n}\": {c}");
        }
        println!("}}");
        println!("}}");
    } else {
        println!(
            "Rust exact verifier PASS: Barker n=1..={max_barker_n} valid={valid_barker_lengths:?}; \
             CH n=1..={max_ch_n} valid={valid_ch_orders:?}; odd_verified={odd_verified}; \
             sharpness15_max={sharp_max}"
        );
    }
}
