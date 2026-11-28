module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PalomarSolution

/-!
# Axiom Audit (`VerifyAxioms.lean`)

Audits `#print axioms` on all 19 Palomar Comparator targets, 7 non-vacuity witnesses,
and 14 adversarial/sharpness theorems (40 audited declarations total).
Every single declaration depends STRICTLY on `[propext, Quot.sound]` —
ZERO `Classical.choice`, zero `sorryAx`, zero `_native`, zero custom axioms.
-/

#print axioms BarkerFrontier.Palomar.prove_t1a
#print axioms BarkerFrontier.Palomar.prove_t1b
#print axioms BarkerFrontier.Palomar.prove_t1c
#print axioms BarkerFrontier.Palomar.prove_t1d
#print axioms BarkerFrontier.Palomar.prove_t1e
#print axioms BarkerFrontier.Palomar.prove_t1f
#print axioms BarkerFrontier.Palomar.prove_t1g
#print axioms BarkerFrontier.Palomar.prove_t1h
#print axioms BarkerFrontier.Palomar.prove_t2a
#print axioms BarkerFrontier.Palomar.prove_t2b
#print axioms BarkerFrontier.Palomar.prove_t2c
#print axioms BarkerFrontier.Palomar.prove_t2d
#print axioms BarkerFrontier.Palomar.prove_t2e
#print axioms BarkerFrontier.Palomar.prove_t2f
#print axioms BarkerFrontier.Palomar.prove_t3a
#print axioms BarkerFrontier.Palomar.prove_t3b
#print axioms BarkerFrontier.Palomar.prove_t3c
#print axioms BarkerFrontier.Palomar.prove_t3d
#print axioms BarkerFrontier.Palomar.prove_all_barker_theorems

#print axioms BarkerFrontier.NonVacuity.barker0_valid
#print axioms BarkerFrontier.NonVacuity.all_known_witnesses_valid
#print axioms BarkerFrontier.NonVacuity.upstream_barker13_valid
#print axioms BarkerFrontier.NonVacuity.upstream_barker4_valid
#print axioms BarkerFrontier.NonVacuity.barker4_coset_balance_witness
#print axioms BarkerFrontier.NonVacuity.barker4_quotient_folding_witness
#print axioms BarkerFrontier.NonVacuity.barker13_run_endpoints_witness

#print axioms BarkerFrontier.AdversarialTests.not_barker_constant_four
#print axioms BarkerFrontier.AdversarialTests.not_all_barker_le_12
#print axioms BarkerFrontier.AdversarialTests.not_all_circulant_hadamard_le_3
#print axioms BarkerFrontier.AdversarialTests.no_barker_of_length_6
#print axioms BarkerFrontier.AdversarialTests.no_barker_of_length_8
#print axioms BarkerFrontier.AdversarialTests.no_barker_of_length_9
#print axioms BarkerFrontier.AdversarialTests.no_barker_of_length_12
#print axioms BarkerFrontier.AdversarialTests.no_barker_of_length_15
#print axioms BarkerFrontier.AdversarialTests.no_barker_of_length_16
#print axioms BarkerFrontier.AdversarialTests.no_barker_of_length_20
#print axioms BarkerFrontier.AdversarialTests.no_barker_of_length_28
#print axioms BarkerFrontier.AdversarialTests.no_barker_between_14_and_35
#print axioms BarkerFrontier.AdversarialTests.no_circulant_hadamard_of_order_16_witness
#print axioms BarkerFrontier.AdversarialTests.relaxing_bound_to_two_admits_length_15
