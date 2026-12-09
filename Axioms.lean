import ArctanPartlySmooth.Final

/-!
# Axiom Hygiene Audit for Rational and Imaginary-Quadratic Angles

Every declaration below must depend ONLY on Lean's standard core axioms:
`[propext, Classical.choice, Quot.sound]`.
-/

-- Zero-custom-definition Mathlib-only headline approximation lower bounds for `arctan(1/2)`:
-- Note: `arctan_half_base_b_irrationality_exponent_one` proves the eventual error lower bound
-- for every `ν > 1` (the upper bound `μ_b ≤ 1`); exact exponent equalities (including the
-- reverse Dirichlet/floor sharpness inequalities) are audited separately below.
#print axioms ArctanPartlySmooth.arctan_half_ridout_denominator
#print axioms ArctanPartlySmooth.arctan_half_partly_smooth_primes
#print axioms ArctanPartlySmooth.arctan_half_fixed_base_partly_smooth
#print axioms ArctanPartlySmooth.arctan_half_base_b_irrationality_exponent_one

-- Structured Milestone 1 endpoints & corollaries for `arctan(1/2)`:
#print axioms ArctanPartlySmooth.arctan_half_fixedBase
#print axioms ArctanPartlySmooth.arctan_half_partlySmooth
#print axioms ArctanPartlySmooth.arctan_half_ridout
#print axioms ArctanPartlySmooth.arctan_half_convergents
#print axioms ArctanPartlySmooth.arctan_half_periodicBlocks
#print axioms ArctanPartlySmooth.arctan_half_mixedRadix

-- Exact exponent equalities (combining the approximation lower bounds with Dirichlet/floor sharpness):
#print axioms ArctanPartlySmooth.arctan_half_baseExponent_eq_one
#print axioms ArctanPartlySmooth.arctan_half_irrationalityExponent_eq_two
#print axioms ArctanPartlySmooth.arctan_half_fixedBase_exponent
#print axioms ArctanPartlySmooth.arctan_half_finitePrime_exponent

-- General rational arctangents `u * arctan(q) + v` (`q ∈ ℚ \ {0, ±1}`, `u ≠ 0`):
#print axioms ArctanPartlySmooth.fixedBase_arctan
#print axioms ArctanPartlySmooth.theorem1_arctan_partlySmooth
#print axioms ArctanPartlySmooth.theorem1_arctan_ridout
#print axioms ArctanPartlySmooth.theorem1_arctan_fixedBase
#print axioms ArctanPartlySmooth.theorem1_arctan_convergents
#print axioms ArctanPartlySmooth.theorem1_arctan_periodicBlocks
#print axioms ArctanPartlySmooth.theorem1_arctan_mixedRadix

-- Legacy arctangent assembly and its circular-logarithm input:
#print axioms ArctanPartlySmooth.finitePrime_arctan
#print axioms ArctanPartlySmooth.gaussian_unit_not_root_of_unity
#print axioms ArctanPartlySmooth.exp_two_mul_I_arctan

-- Imaginary-quadratic circular-logarithm inputs and denominator bounds:
#print axioms ArctanPartlySmooth.quadratic_unit_not_root_of_unity
#print axioms ArctanPartlySmooth.exp_two_mul_I_arcsin
#print axioms ArctanPartlySmooth.ridout_arctan_quadratic
#print axioms ArctanPartlySmooth.finitePrime_arctan_quadratic
#print axioms ArctanPartlySmooth.fixedBase_arctan_quadratic
#print axioms ArctanPartlySmooth.ridout_arccos_quadratic
#print axioms ArctanPartlySmooth.finitePrime_arccos_quadratic
#print axioms ArctanPartlySmooth.fixedBase_arccos_quadratic
#print axioms ArctanPartlySmooth.ridout_arcsin_quadratic
#print axioms ArctanPartlySmooth.finitePrime_arcsin_quadratic
#print axioms ArctanPartlySmooth.fixedBase_arcsin_quadratic
