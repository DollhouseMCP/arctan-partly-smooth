import ArctanPartlySmooth.Statements
import ArctanPartlySmooth.Assembly
import ArctanPartlySmooth.FinitePrimes
import ArctanPartlySmooth.Corollaries

/-!
# Final assembly for Milestone 1: `arctan(1/2)` and Rational Arctangents `arctan(q)`

Assembles:
* `fixedBase_arctan`: fixed-base partly smooth lower bound for `Real.arctan (q : ℝ)`
  (`q ∈ ℚ`, `q ≠ 0`, `|q| ≠ 1`) via Gaussian clearing in `ℤ[i]` (`Zsqrtd (-1)`).
* `arctan_half_fixedBase`, `arctan_half_partlySmooth`, `arctan_half_ridout`:
  flagship Milestone 1 endpoints for `Real.arctan (1 / 2 : ℝ)`.
* `theorem1_arctan_partlySmooth`, `theorem1_arctan_ridout`, `theorem1_arctan_fixedBase`:
  full rational affine family `u * Real.arctan (q : ℝ) + v`.
* Corollaries for `arctan(1/2)` and `u * arctan(q) + v`:
  - `μ(x) = 2` (consistent with Casper Oct 2026 & Chudnovsky arXiv:2610.28079),
  - `μ_b(x) = 1` (`v_b(x) = 0`),
  - exact partly smooth exponents `= 1 + δ` (`0 ≤ δ ≤ 1`),
  - convergent smooth content `s_S(q_k) = q_k^{o(1)}` & `v_ℓ(q_k) = o(log q_k)`,
  - uniform growing-period block bound `L < 2k + ε(n + k)`,
  - unbounded mixed-radix logarithmic run bound.
-/

set_option autoImplicit false

namespace ArctanPartlySmooth

/-- Fixed-base partly smooth lower bound for `Real.arctan (q : ℝ)` (`q : ℚ`, `q ≠ 0`, `|q| ≠ 1`),
using Gaussian integers `ℤ[i]` (`Zsqrtd (-1)`). -/
theorem fixedBase_arctan (q : ℚ) (hq0 : q ≠ 0) (hq1 : |q| ≠ 1) {b : ℕ} (hb : 2 ≤ b) :
    FixedBaseLowerBound (Real.arctan (q : ℝ)) b := by
  let a : ℤ := q.num
  let m : ℕ := q.den
  have hm : 0 < m := q.pos
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have ha : a ≠ 0 := Rat.num_ne_zero.mpr hq0
  have hne : |a| ≠ |(m : ℤ)| := by
    intro heq
    apply hq1
    have h1 : |a| = (m : ℤ) := by rwa [abs_of_pos (by exact_mod_cast hm : (0 : ℤ) < m)] at heq
    have hq_abs : |q| = (|a| : ℚ) / (m : ℚ) := by
      have hdef : q = (a : ℚ) / (m : ℚ) := (Rat.num_div_den q).symm
      rw [hdef, abs_div, abs_of_pos (by exact_mod_cast hm : (0 : ℚ) < m), Int.cast_abs]
    have h1Q : ((|a| : ℤ) : ℚ) = (m : ℚ) := by exact_mod_cast h1
    rw [hq_abs, h1Q, div_self (by exact_mod_cast hm.ne')]
  let A : Zsqrtd (-(1 : ℤ)) := ⟨(m : ℤ), a⟩
  let B : Zsqrtd (-(1 : ℤ)) := ⟨(m : ℤ), -a⟩
  have hAne : A ≠ 0 := by
    intro h0
    have hre : (m : ℤ) = 0 := congrArg Zsqrtd.re h0
    exact hmZ hre
  have hBne : B ≠ 0 := by
    intro h0
    have hre : (m : ℤ) = 0 := congrArg Zsqrtd.re h0
    exact hmZ hre
  have hqR : (q : ℝ) = (a : ℝ) * Real.sqrt (1 : ℕ) / (m : ℝ) := by
    simp [a, m, Rat.cast_def]
  have hexp : Complex.exp (zsqrtdToComplex 1 (zsqrtdScale 1) * (Real.arctan (q : ℝ) : ℂ)) =
      zsqrtdToComplex 1 A / zsqrtdToComplex 1 B := by
    rw [zsqrtdToComplex_scale, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, mul_one, hqR]
    have h := exp_two_mul_I_arctan (d := 1) le_rfl a hm
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hrou : ∀ N : ℕ, 0 < N → (zsqrtdToComplex 1 A / zsqrtdToComplex 1 B) ^ N ≠ 1 :=
    gaussian_unit_not_root_of_unity ha hmZ hne
  exact fixedBase_moving_centre (d := 1) le_rfl hAne hBne hexp hrou hb

/-- Finite-prime partly smooth lower bound for `Real.arctan (q : ℝ)` (`q ≠ 0`, `|q| ≠ 1`). -/
theorem finitePrime_arctan (q : ℚ) (hq0 : q ≠ 0) (hq1 : |q| ≠ 1) :
    FinitePrimeLowerBound (Real.arctan (q : ℝ)) :=
  finitePrime_of_fixedBase fun _b hb => fixedBase_arctan q hq0 hq1 hb

/-! ## Milestone 1 Flagship Theorems: `arctan(1/2)` -/

private theorem half_ne_zero : ((1 / 2 : ℚ) : ℚ) ≠ 0 := by norm_num
private theorem abs_half_ne_one : |(1 / 2 : ℚ)| ≠ 1 := by norm_num

/-- **Milestone 1 Flagship (Fixed-base partly smooth for `arctan(1/2)`).** -/
theorem arctan_half_fixedBase : StatementArctanHalf_fixedBase := by
  intro b hb
  simpa using fixedBase_arctan (1 / 2 : ℚ) half_ne_zero abs_half_ne_one hb

/-- **Milestone 1 Flagship (Finite-prime partly smooth for `arctan(1/2)`).** -/
theorem arctan_half_partlySmooth : StatementArctanHalf_partlySmooth := by
  unfold StatementArctanHalf_partlySmooth
  simpa using finitePrime_arctan (1 / 2 : ℚ) half_ne_zero abs_half_ne_one

/-- **Milestone 1 Flagship (Uniform denominator Ridout for `arctan(1/2)`):**
for every finite set `S` and `ε > 0`, `|arctan(1/2) - p / q| > s_S(q) * q^(-(2 + ε))`
for all sufficiently large `q` and all `p : ℤ` (including unreduced fractions). -/
theorem arctan_half_ridout : StatementArctanHalf_ridout :=
  denominatorRidout_of_finitePrime arctan_half_partlySmooth

theorem arctan_half_convergents : ConvergentSmoothContent (Real.arctan (1 / 2 : ℝ)) :=
  convergentSmoothContent_of_finitePrime arctan_half_partlySmooth

theorem arctan_half_periodicBlocks : UniformPeriodicBlockBound (Real.arctan (1 / 2 : ℝ)) :=
  uniformPeriodicBlockBound_of_ridout arctan_half_ridout

theorem arctan_half_mixedRadix : UnboundedMixedRadixRunBound (Real.arctan (1 / 2 : ℝ)) :=
  unboundedMixedRadixRunBound_of_finitePrime arctan_half_partlySmooth

theorem arctan_half_fixedBase_exponent (b : ℕ) (hb : 2 ≤ b) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    fixedBaseExponent (Real.arctan (1 / 2 : ℝ)) b δ = 1 + δ :=
  fixedBaseExponent_eq arctan_half_partlySmooth hb hδ0 hδ1

theorem arctan_half_finitePrime_exponent (S : Finset ℕ) (hS : ∃ p ∈ S, Nat.Prime p)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    finitePrimeExponent (Real.arctan (1 / 2 : ℝ)) S δ = 1 + δ :=
  finitePrimeExponent_eq arctan_half_partlySmooth hS hδ0 hδ1

/-- Sharp equality `baseExponent b (arctan(1/2)) = 1` (combining the `ν > 1` approximation lower
bound with the elementary floor-approximation reverse inequality). -/
theorem arctan_half_baseExponent_eq_one (b : ℕ) (hb : 2 ≤ b) :
    baseExponent b (Real.arctan (1 / 2 : ℝ)) = 1 :=
  baseExponent_eq_one arctan_half_partlySmooth hb

/-- Sharp equality `irrationalityExponent (arctan(1/2)) = 2` (consistent with Casper Oct 2026
and Chudnovsky arXiv:2610.28079). -/
theorem arctan_half_irrationalityExponent_eq_two :
    irrationalityExponent (Real.arctan (1 / 2 : ℝ)) = 2 :=
  irrationalityExponent_eq_two arctan_half_partlySmooth

/-! ## Zero-custom-definition Mathlib-only headline theorems for `arctan(1/2)` -/

/-- **Headline 1 (Denominator Ridout for `arctan(1/2)`):**
Zero custom definitions — plain Mathlib only. Quantifies over all `p : ℤ` (including unreduced
fractions), with `1 ≤ Q` guard and no `gcd(b, 5) = 1` restriction. -/
theorem arctan_half_ridout_denominator :
    ∀ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) →
    ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, 1 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
      ∀ s c : ℕ, q = c * s → (∀ l : ℕ, Nat.Prime l → l ∣ s → l ∈ S) →
      ∀ p : ℤ,
        ((s : ℝ) / (q : ℝ) ^ (2 + ε)) < |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / (q : ℝ)| := by
  intro S _hS ε hε
  obtain ⟨Q₀, hQ₀⟩ := arctan_half_ridout S ε hε
  refine ⟨max Q₀ 1, le_max_right _ _, fun q hq s c hqcs hsS p => ?_⟩
  have hqQ₀ : Q₀ ≤ q := le_trans (le_max_left _ _) hq
  have hqpos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hq)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hspos : 0 < s := by
    by_contra h
    have hs0 : s = 0 := by omega
    rw [hs0, mul_zero] at hqcs
    omega
  have hcpos : 0 < c := by
    by_contra h
    have hc0 : c = 0 := by omega
    rw [hc0, zero_mul] at hqcs
    omega
  have hs_dvd_smooth : s ∣ smoothPart S q := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hspos.ne']
    unfold smoothPart
    have hsub : s.primeFactors ⊆ S.filter Nat.Prime := fun l hl =>
      Finset.mem_filter.mpr
        ⟨hsS l (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl),
          Nat.prime_of_mem_primeFactors hl⟩
    calc ∏ l ∈ s.primeFactors, l ^ s.factorization l
        ∣ ∏ l ∈ s.primeFactors, l ^ q.factorization l := by
          apply Finset.prod_dvd_prod_of_dvd
          intro l _
          apply Nat.pow_dvd_pow
          rw [hqcs, Nat.factorization_mul hcpos.ne' hspos.ne']
          simp
      _ ∣ ∏ l ∈ S.filter Nat.Prime, l ^ q.factorization l :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hs_le : (s : ℝ) ≤ (smoothPart S q : ℝ) :=
    by exact_mod_cast Nat.le_of_dvd (smoothPart_pos S q) hs_dvd_smooth
  have hlow := hQ₀ q hqQ₀ p
  calc (s : ℝ) / (q : ℝ) ^ (2 + ε)
      = (s : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by
        rw [Real.rpow_neg hqR.le, div_eq_mul_inv]
    _ ≤ (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) :=
        mul_le_mul_of_nonneg_right hs_le (Real.rpow_nonneg hqR.le _)
    _ < |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / (q : ℝ)| := hlow

/-- **Headline 2 (Finite-prime partly smooth bound for `arctan(1/2)`):**
Zero custom definitions — plain Mathlib only. -/
theorem arctan_half_partly_smooth_primes :
    ∀ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) →
    ∀ δ ε : ℝ, 0 ≤ δ → 0 < ε →
      ∃ Q : ℕ, 1 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
      ∀ s c : ℕ, q = c * s → (∀ l : ℕ, Nat.Prime l → l ∣ s → l ∈ S) →
      (c : ℝ) ≤ (q : ℝ) ^ δ →
      ∀ p : ℤ,
        (q : ℝ) ^ (-(1 + δ + ε)) < |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / (q : ℝ)| := by
  intro S hS δ ε _hδ hε
  obtain ⟨Q, hQ1, hQ⟩ := arctan_half_ridout_denominator S hS ε hε
  refine ⟨Q, hQ1, fun q hq s c hqcs hsS hco p => ?_⟩
  have hqpos : 0 < q := lt_of_lt_of_le hQ1 hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hlow := hQ q hq s c hqcs hsS p
  have hcsR : (c : ℝ) * (s : ℝ) = (q : ℝ) := by exact_mod_cast hqcs.symm
  have hs_ge : (q : ℝ) ^ (1 - δ) ≤ (s : ℝ) := by
    have hmul : (q : ℝ) ^ δ * (q : ℝ) ^ (1 - δ) ≤ (q : ℝ) ^ δ * (s : ℝ) := by
      calc (q : ℝ) ^ δ * (q : ℝ) ^ (1 - δ)
          = (q : ℝ) := by rw [← Real.rpow_add hqR, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
        _ = (c : ℝ) * (s : ℝ) := hcsR.symm
        _ ≤ (q : ℝ) ^ δ * (s : ℝ) := mul_le_mul_of_nonneg_right hco (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hqR δ)
  have hstep : (q : ℝ) ^ (-(1 + δ + ε)) ≤ (s : ℝ) / (q : ℝ) ^ (2 + ε) := by
    calc (q : ℝ) ^ (-(1 + δ + ε))
        = (q : ℝ) ^ (1 - δ) / (q : ℝ) ^ (2 + ε) := by
          rw [← Real.rpow_sub hqR]; congr 1; ring
      _ ≤ (s : ℝ) / (q : ℝ) ^ (2 + ε) :=
          div_le_div_of_nonneg_right hs_ge (Real.rpow_nonneg hqR.le _)
  exact hstep.trans_lt hlow

/-- **Headline 3 (Fixed-base partly smooth bound for `arctan(1/2)`):**
Zero custom definitions — plain Mathlib only. -/
theorem arctan_half_fixed_base_partly_smooth :
    ∀ b : ℕ, 2 ≤ b →
    ∀ δ ε : ℝ, 0 ≤ δ → 0 < ε →
      ∃ Q : ℕ, 1 ≤ Q ∧ ∀ c n : ℕ, Q ≤ c * b ^ n →
      (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ →
      ∀ p : ℤ,
        ((c * b ^ n : ℕ) : ℝ) ^ (-(1 + δ + ε)) <
          |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)| := by
  intro b hb δ ε hδ hε
  obtain ⟨Q, hQ1, hQ⟩ := arctan_half_partly_smooth_primes b.primeFactors
    (fun _ hl => Nat.prime_of_mem_primeFactors hl) δ ε hδ hε
  refine ⟨Q, hQ1, fun c n hq hco p => ?_⟩
  refine hQ (c * b ^ n) hq (b ^ n) c rfl ?_ hco p
  intro l hl hdvd
  exact Nat.mem_primeFactors.mpr ⟨hl, hl.dvd_of_dvd_pow hdvd, by omega⟩

/-- **Headline 4 (Base-`b` approximation lower bound for `arctan(1/2)` at every `ν > 1`):**
Zero custom definitions — plain Mathlib only. Proves the eventual lower bound on approximation
error for all `ν > 1` (i.e. the upper bound `μ_b(arctan(1/2)) ≤ 1`, equivalently `v_b ≤ 0`);
the companion sharpness equality `μ_b = 1` is `arctan_half_baseExponent_eq_one`. -/
theorem arctan_half_base_b_irrationality_exponent_one :
    ∀ b : ℕ, 2 ≤ b → ∀ ν : ℝ, 1 < ν →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
        ((b : ℝ) ^ n) ^ (-ν) < |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / (b : ℝ) ^ n| := by
  intro b hb ν hν
  obtain ⟨Q, _hQ1, hQ⟩ := arctan_half_fixed_base_partly_smooth b hb 0 (ν - 1) le_rfl (by linarith)
  refine ⟨Q, fun n hn p => ?_⟩
  have hQbn : Q ≤ 1 * b ^ n := by
    rw [one_mul]
    exact hn.trans (Nat.lt_pow_self (by omega : 1 < b)).le
  have hlow := hQ 1 n hQbn (by simp) p
  simpa only [one_mul, Nat.cast_pow, show (1 : ℝ) + 0 + (ν - 1) = ν by ring] using hlow

/-! ## General Rational Arctangents `u * arctan(q) + v` (`q ≠ 0`, `|q| ≠ 1`) -/

/-- **Theorem 1 (Finite-prime partly smooth bound for `u * arctan(q) + v`).** -/
theorem theorem1_arctan_partlySmooth : StatementTheorem1_arctan_partlySmooth := by
  intro q hq0 hq1 u hu v
  exact finitePrime_affine (finitePrime_arctan q hq0 hq1) u hu v

/-- **Theorem 1 (Uniform denominator Ridout bound for `u * arctan(q) + v`).** -/
theorem theorem1_arctan_ridout : StatementTheorem1_arctan_ridout := by
  intro q hq0 hq1 u hu v
  exact denominatorRidout_of_finitePrime (theorem1_arctan_partlySmooth q hq0 hq1 u hu v)

/-- **Theorem 1 (Fixed-base partly smooth bound for `u * arctan(q) + v`).** -/
theorem theorem1_arctan_fixedBase : StatementTheorem1_arctan_fixedBase := by
  intro q hq0 hq1 u hu v b hb
  exact fixedBase_of_finitePrime (theorem1_arctan_partlySmooth q hq0 hq1 u hu v) hb

theorem theorem1_arctan_convergents (q : ℚ) (hq0 : q ≠ 0) (hq1 : |q| ≠ 1)
    (u : ℚ) (hu : u ≠ 0) (v : ℚ) :
    ConvergentSmoothContent ((u : ℝ) * Real.arctan (q : ℝ) + v) :=
  convergentSmoothContent_of_finitePrime (theorem1_arctan_partlySmooth q hq0 hq1 u hu v)

theorem theorem1_arctan_periodicBlocks (q : ℚ) (hq0 : q ≠ 0) (hq1 : |q| ≠ 1)
    (u : ℚ) (hu : u ≠ 0) (v : ℚ) :
    UniformPeriodicBlockBound ((u : ℝ) * Real.arctan (q : ℝ) + v) :=
  uniformPeriodicBlockBound_of_ridout (theorem1_arctan_ridout q hq0 hq1 u hu v)

theorem theorem1_arctan_mixedRadix (q : ℚ) (hq0 : q ≠ 0) (hq1 : |q| ≠ 1)
    (u : ℚ) (hu : u ≠ 0) (v : ℚ) :
    UnboundedMixedRadixRunBound ((u : ℝ) * Real.arctan (q : ℝ) + v) :=
  unboundedMixedRadixRunBound_of_finitePrime (theorem1_arctan_partlySmooth q hq0 hq1 u hu v)

end ArctanPartlySmooth
