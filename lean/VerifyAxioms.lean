-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import PalomarSolution

/-!
# Axiom Audit (`VerifyAxioms.lean`)

Audits `#print axioms` on every exported Palomar theorem, non-vacuity witness,
and adversarial sharpness theorem. Zero `sorryAx`, zero `_native`, zero custom axioms.
-/

#print axioms BarkerFrontier.Palomar.prove_t1a
#print axioms BarkerFrontier.Palomar.prove_t1b
#print axioms BarkerFrontier.Palomar.prove_t1c
#print axioms BarkerFrontier.Palomar.prove_t1d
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

#print axioms BarkerFrontier.NonVacuity.all_known_witnesses_valid
#print axioms BarkerFrontier.NonVacuity.upstream_barker13_valid
#print axioms BarkerFrontier.NonVacuity.upstream_barker4_valid
#print axioms BarkerFrontier.AdversarialTests.not_barker_constant_four
#print axioms BarkerFrontier.AdversarialTests.no_barker_of_length_9
#print axioms BarkerFrontier.AdversarialTests.no_barker_of_length_15
#print axioms BarkerFrontier.AdversarialTests.relaxing_bound_to_two_admits_length_15
