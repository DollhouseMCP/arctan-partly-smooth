import Mathlib
import ArctanPartlySmooth.Final

/-!
# Positive & Negative Fidelity Controls for Milestone 1 (`arctan(1/2)`)

Satisfies every item of the independent fidelity audit checklist:
1. **Independent plain-Mathlib statement comparator:** verifies `arctan_half_ridout` and
   `arctan_half_partlySmooth` inhabit raw Mathlib types without abbreviations.
2. **Positive control (`δ = 0`):** recovers the same-base exponent-1 bound
   (`v_b(arctan(1/2)) = 0`, `baseExponent b (Real.arctan (1 / 2 : ℝ)) = 1`).
3. **Positive control (`δ = 1`):** recovers the unrestricted exponent-2 bound
   (`irrationalityExponent (Real.arctan (1 / 2 : ℝ)) = 2`, matching Casper Oct 2026 &
   Chudnovsky arXiv:2610.28079).
4. **Explicit `2×2` negative control (cheap label defeats unconditional `b`-divisibility):**
   constructs a concrete `2×2` matrix over `ℤ[i]` (`Zsqrtd (-1)`) with `b = 2` where one
   surviving cheap label (`e _ 0 = 0`) and one expensive label (`e _ 1 = 1`) give `det = 2`,
   so `2^2 ∤ det` (and with two cheap labels `e _ _ = 0`, `det = 1`, so `2 ∤ det`).
5. **Negative sharpness control:** proves the threshold `1 + δ` cannot be tightened to `ν = 1 + δ`
   for `Real.arctan (1 / 2 : ℝ)`.
-/

set_option autoImplicit false

open Filter
open scoped BigOperators Topology

namespace ArctanPartlySmoothControls

/-! ## 1. Independent plain-Mathlib statement fidelity checks -/

/-- Raw Mathlib type check for `arctan_half_ridout_denominator` (Headline 1). -/
example :
    ∀ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) →
    ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, 1 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
      ∀ s c : ℕ, q = c * s → (∀ l : ℕ, Nat.Prime l → l ∣ s → l ∈ S) →
      ∀ p : ℤ,
        ((s : ℝ) / (q : ℝ) ^ (2 + ε)) < |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / (q : ℝ)| :=
  ArctanPartlySmooth.arctan_half_ridout_denominator

/-- Raw Mathlib type check for `arctan_half_partly_smooth_primes` (Headline 2). -/
example :
    ∀ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) →
    ∀ δ ε : ℝ, 0 ≤ δ → 0 < ε →
      ∃ Q : ℕ, 1 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
      ∀ s c : ℕ, q = c * s → (∀ l : ℕ, Nat.Prime l → l ∣ s → l ∈ S) →
      (c : ℝ) ≤ (q : ℝ) ^ δ →
      ∀ p : ℤ,
        (q : ℝ) ^ (-(1 + δ + ε)) < |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / (q : ℝ)| :=
  ArctanPartlySmooth.arctan_half_partly_smooth_primes

/-- Raw Mathlib type check for `arctan_half_fixed_base_partly_smooth` (Headline 3). -/
example :
    ∀ b : ℕ, 2 ≤ b →
    ∀ δ ε : ℝ, 0 ≤ δ → 0 < ε →
      ∃ Q : ℕ, 1 ≤ Q ∧ ∀ c n : ℕ, Q ≤ c * b ^ n →
      (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ →
      ∀ p : ℤ,
        ((c * b ^ n : ℕ) : ℝ) ^ (-(1 + δ + ε)) <
          |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)| :=
  ArctanPartlySmooth.arctan_half_fixed_base_partly_smooth

/-- Raw Mathlib type check for `arctan_half_base_b_irrationality_exponent_one` (Headline 4). -/
example :
    ∀ b : ℕ, 2 ≤ b → ∀ ν : ℝ, 1 < ν →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
        ((b : ℝ) ^ n) ^ (-ν) < |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / (b : ℝ) ^ n| :=
  ArctanPartlySmooth.arctan_half_base_b_irrationality_exponent_one

/-- Raw Mathlib type check for `arctan_half_ridout` (quantifies over ALL `p : ℤ`, including unreduced). -/
example :
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
        ((∏ ℓ ∈ S.filter Nat.Prime, ℓ ^ q.factorization ℓ : ℕ) : ℝ) *
            (q : ℝ) ^ (-(2 + ε)) <
          |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / q| :=
  ArctanPartlySmooth.arctan_half_ridout

/-- Raw Mathlib type check for `arctan_half_partlySmooth`. -/
example :
    ∀ S : Finset ℕ, ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
        ((q / (∏ ℓ ∈ S.filter Nat.Prime, ℓ ^ q.factorization ℓ) : ℕ) : ℝ) ≤ (q : ℝ) ^ δ →
        ∀ p : ℤ,
          (q : ℝ) ^ (-ν) < |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / q| :=
  ArctanPartlySmooth.arctan_half_partlySmooth

/-! ## 2. Positive control: `δ = 0` yields the same-base exponent-1 bound (`v_b = 0`) -/

theorem control_delta_zero_sameBase (b : ℕ) (hb : 2 ≤ b) (ν : ℝ) (hν : 1 < ν) :
    ∃ Q : ℕ, ∀ n : ℕ, Q ≤ b ^ n → ∀ p : ℤ,
      ((b ^ n : ℕ) : ℝ) ^ (-ν) < |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / ((b ^ n : ℕ) : ℝ)| := by
  obtain ⟨Q, hQ⟩ := ArctanPartlySmooth.arctan_half_fixedBase b hb 0 ν le_rfl zero_le_one (by linarith)
  refine ⟨Q, fun n hn p => ?_⟩
  simpa using hQ 1 n le_rfl (by simpa using hn) (by simp) p

theorem control_delta_zero_baseExponent (b : ℕ) (hb : 2 ≤ b) :
    ArctanPartlySmooth.baseExponent b (Real.arctan (1 / 2 : ℝ)) = 1 :=
  ArctanPartlySmooth.baseExponent_eq_one ArctanPartlySmooth.arctan_half_partlySmooth hb

/-! ## 3. Positive control: `δ = 1` yields the unrestricted exponent-2 bound -/

theorem control_delta_one_unrestricted (ν : ℝ) (hν : 2 < ν) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      (q : ℝ) ^ (-ν) < |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / q| := by
  obtain ⟨Q, hQ⟩ := ArctanPartlySmooth.arctan_half_partlySmooth ∅ 1 ν zero_le_one le_rfl (by linarith)
  refine ⟨Q, fun q hq p => hQ q hq ?_ p⟩
  rw [Real.rpow_one]
  exact_mod_cast ArctanPartlySmooth.cofactorPart_le_self ∅ q

theorem control_delta_one_irrationalityExponent :
    ArctanPartlySmooth.irrationalityExponent (Real.arctan (1 / 2 : ℝ)) = 2 :=
  ArctanPartlySmooth.irrationalityExponent_eq_two ArctanPartlySmooth.arctan_half_partlySmooth

/-! ## 4. Explicit `2×2` negative controls over `ℤ[i]` (`Zsqrtd (-1)`) -/

/-- **Entry-level Gaussian cleared-entry fixture (Puck Review Note 1):**
Fixes `K = 2`, `j = 1`, `p = 1`, arbitrary even `q ≠ 0`, `G = X`, `A = 3 + 4i`, `B = 5`,
`lcm = 1`, rows `(s, β) = (1, 0), (0, 0)`, columns `(h, α) = (0, 2), (1, 2)`, and column
clearing `B^(K * h) * q^α` directly on `OAIFormalLogAdapter.centeredEntry`.
This is an **entry-level fixture** (row/column simplex weight budgets and truncation orders
are not imposed); its exact determinant is `-15 - 20i ∈ ℤ[i]`, which is NOT divisible by `2`
despite `2 ∣ q`, proving that surviving cheap labels (`a = 0`) defeat unconditional `b`-divisibility. -/
theorem negative_control_entry_fixture_puck (q : ℕ) (hq : q ≠ 0) (_heven : 2 ∣ q) :
    let A : Zsqrtd (-1) := ⟨3, 4⟩
    let B : Zsqrtd (-1) := ⟨5, 0⟩
    let rowS : Fin 2 → ℕ := ![1, 0]
    let colH : Fin 2 → ℕ := ![0, 1]
    let M : Matrix (Fin 2) (Fin 2) ℂ := fun r c =>
      ((q : ℂ) ^ 2 * (ArctanPartlySmooth.zsqrtdToComplex 1 B) ^ (2 * colH c)) *
        IrrationalityReview.OAIFormalLogAdapter.centeredEntry
          ((ArctanPartlySmooth.zsqrtdToComplex 1 A / ArctanPartlySmooth.zsqrtdToComplex 1 B) ^ 1)
          (fun _ : Fin 1 => (1 : ℂ) / (q : ℂ))
          (fun _ : Fin 1 => Polynomial.X)
          1 (rowS r) (fun _ => 0) (colH c) (fun _ => 2)
    M.det = ArctanPartlySmooth.zsqrtdToComplex 1 ⟨-15, -20⟩ ∧
      ¬ ((2 : Zsqrtd (-1)) ∣ ⟨-15, -20⟩) := by
  intro A B rowS colH M
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hBne : ArctanPartlySmooth.zsqrtdToComplex 1 B ≠ 0 := by
    simp [B, ArctanPartlySmooth.zsqrtdToComplex]
  have hentry : ∀ r c : Fin 2,
      IrrationalityReview.OAIFormalLogAdapter.centeredEntry
          ((ArctanPartlySmooth.zsqrtdToComplex 1 A / ArctanPartlySmooth.zsqrtdToComplex 1 B) ^ 1)
          (fun _ : Fin 1 => (1 : ℂ) / (q : ℂ))
          (fun _ : Fin 1 => Polynomial.X)
          1 (rowS r) (fun _ => 0) (colH c) (fun _ => 2) =
        (ArctanPartlySmooth.zsqrtdToComplex 1 A / ArctanPartlySmooth.zsqrtdToComplex 1 B) ^ (colH c) *
          (((1 + Polynomial.X : Polynomial ℂ) ^ (colH c) *
            (Polynomial.C ((1 : ℂ) / (q : ℂ)) + Polynomial.X) ^ 2).coeff (rowS r)) := by
    intro r c
    rw [IrrationalityReview.OAIFormalLogAdapter.centeredEntry_eq_original_entry,
      OAI.PiExponent.InterpolationMatrix.entry_eq_binomial_product]
    simp [Fin.prod_univ_one]
  have hM00 : M 0 0 = 2 * (q : ℂ) := by
    dsimp only [M]
    rw [hentry 0 0]
    simp only [rowS, colH, Matrix.cons_val_zero, pow_zero, mul_zero, mul_one, one_mul]
    rw [show (Polynomial.C ((1 : ℂ) / (q : ℂ)) + Polynomial.X) ^ 2 =
        Polynomial.C ((1 / (q : ℂ)) ^ 2) + Polynomial.C (2 * (1 / (q : ℂ))) * Polynomial.X +
          Polynomial.X ^ 2 by
      simp only [map_pow, map_mul, map_ofNat]; ring]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    field_simp [hqC]
    ring
  have hM10 : M 1 0 = 1 := by
    dsimp only [M]
    rw [hentry 1 0]
    simp only [rowS, colH, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
      pow_zero, mul_zero, mul_one, one_mul]
    rw [show (Polynomial.C ((1 : ℂ) / (q : ℂ)) + Polynomial.X) ^ 2 =
        Polynomial.C ((1 / (q : ℂ)) ^ 2) + Polynomial.C (2 * (1 / (q : ℂ))) * Polynomial.X +
          Polynomial.X ^ 2 by
      simp only [map_pow, map_mul, map_ofNat]; ring]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    field_simp [hqC]
  have hM01 : M 0 1 = (1 + 2 * (q : ℂ)) *
      (ArctanPartlySmooth.zsqrtdToComplex 1 B * ArctanPartlySmooth.zsqrtdToComplex 1 A) := by
    dsimp only [M]
    rw [hentry 0 1]
    simp only [rowS, colH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      pow_one, mul_one]
    rw [show (1 + Polynomial.X : Polynomial ℂ) *
        (Polynomial.C ((1 : ℂ) / (q : ℂ)) + Polynomial.X) ^ 2 =
        Polynomial.C ((1 / (q : ℂ)) ^ 2) +
          Polynomial.C ((1 / (q : ℂ)) ^ 2 + 2 * (1 / (q : ℂ))) * Polynomial.X +
          Polynomial.C (2 * (1 / (q : ℂ)) + 1) * Polynomial.X ^ 2 + Polynomial.X ^ 3 by
      simp only [map_add, map_pow, map_mul, map_ofNat, map_one]; ring]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    field_simp [hqC, hBne]
    ring
  have hM11 : M 1 1 =
      ArctanPartlySmooth.zsqrtdToComplex 1 B * ArctanPartlySmooth.zsqrtdToComplex 1 A := by
    dsimp only [M]
    rw [hentry 1 1]
    simp only [rowS, colH, Matrix.cons_val_one, Matrix.head_cons, pow_one, mul_one]
    rw [show (1 + Polynomial.X : Polynomial ℂ) *
        (Polynomial.C ((1 : ℂ) / (q : ℂ)) + Polynomial.X) ^ 2 =
        Polynomial.C ((1 / (q : ℂ)) ^ 2) +
          Polynomial.C ((1 / (q : ℂ)) ^ 2 + 2 * (1 / (q : ℂ))) * Polynomial.X +
          Polynomial.C (2 * (1 / (q : ℂ)) + 1) * Polynomial.X ^ 2 + Polynomial.X ^ 3 by
      simp only [map_add, map_pow, map_mul, map_ofNat, map_one]; ring]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    field_simp [hqC, hBne]
    ring
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two, hM00, hM10, hM01, hM11]
    simp [A, B, ArctanPartlySmooth.zsqrtdToComplex]
    ring
  · rintro ⟨w, hw⟩
    have hre : (-15 : ℤ) = 2 * w.re := by
      have := congrArg Zsqrtd.re hw
      simpa [Zsqrtd.mul_re] using this
    omega

/-- **Entry-level `arctan(1/2)` fixture wired to `circularColumnScale` and `zsqrtdScale 1` (`2i`):**
Uses `A = 2 + i`, `B = 2 - i`, `K = 2`, `j = 1`, `p = 1`, arbitrary `q ≠ 0` with `3 ∣ q`,
`G = X`, rows `(s, β) = (1, 0), (0, 0)`, columns `(h, α) = (0, 2), (1, 2)`, and exact
`circularColumnScale 1 B 2 h (fun _ => q) (fun _ => 2)` (`B^((K-1)h) * q^2`).
This is an **entry-level fixture** (not a production simplex minor); its determinant is
`-32 - 16i ∈ ℤ[i]`, which is NOT divisible by `3` despite `3 ∣ q`. -/
theorem negative_control_entry_fixture_arctan_half_odd_base (q : ℕ) (hq : q ≠ 0) (_h3 : 3 ∣ q) :
    let A : Zsqrtd (-1) := ⟨2, 1⟩
    let B : Zsqrtd (-1) := ⟨2, -1⟩
    let rowS : Fin 2 → ℕ := ![1, 0]
    let colH : Fin 2 → ℕ := ![0, 1]
    let M : Matrix (Fin 2) (Fin 2) ℂ := fun r c =>
      ArctanPartlySmooth.circularColumnScale 1 B 2 (colH c) (fun _ : Fin 1 => q) (fun _ => 2) *
        IrrationalityReview.OAIFormalLogAdapter.centeredEntry
          ((ArctanPartlySmooth.zsqrtdToComplex 1 A / ArctanPartlySmooth.zsqrtdToComplex 1 B) ^ 1)
          (fun _ : Fin 1 => ArctanPartlySmooth.zsqrtdToComplex 1 (ArctanPartlySmooth.zsqrtdScale 1) *
            (1 : ℂ) / (q : ℂ))
          (fun _ : Fin 1 => Polynomial.X)
          1 (rowS r) (fun _ => 0) (colH c) (fun _ => 2)
    M.det = ArctanPartlySmooth.zsqrtdToComplex 1 ⟨-32, -16⟩ ∧
      ¬ ((3 : Zsqrtd (-1)) ∣ ⟨-32, -16⟩) := by
  intro A B rowS colH M
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hBne : ArctanPartlySmooth.zsqrtdToComplex 1 B ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [B, ArctanPartlySmooth.zsqrtdToComplex] at hre
  have hscale : ArctanPartlySmooth.zsqrtdToComplex 1 (ArctanPartlySmooth.zsqrtdScale 1) =
      2 * Complex.I := by
    simp [ArctanPartlySmooth.zsqrtdToComplex_scale]
  have hentry : ∀ r c : Fin 2,
      IrrationalityReview.OAIFormalLogAdapter.centeredEntry
          ((ArctanPartlySmooth.zsqrtdToComplex 1 A / ArctanPartlySmooth.zsqrtdToComplex 1 B) ^ 1)
          (fun _ : Fin 1 => ArctanPartlySmooth.zsqrtdToComplex 1 (ArctanPartlySmooth.zsqrtdScale 1) *
            (1 : ℂ) / (q : ℂ))
          (fun _ : Fin 1 => Polynomial.X)
          1 (rowS r) (fun _ => 0) (colH c) (fun _ => 2) =
        (ArctanPartlySmooth.zsqrtdToComplex 1 A / ArctanPartlySmooth.zsqrtdToComplex 1 B) ^ (colH c) *
          (((1 + Polynomial.X : Polynomial ℂ) ^ (colH c) *
            (Polynomial.C (2 * Complex.I / (q : ℂ)) + Polynomial.X) ^ 2).coeff (rowS r)) := by
    intro r c
    rw [IrrationalityReview.OAIFormalLogAdapter.centeredEntry_eq_original_entry,
      OAI.PiExponent.InterpolationMatrix.entry_eq_binomial_product, hscale]
    simp [Fin.prod_univ_one]
  have hcol : ∀ c : Fin 2,
      ArctanPartlySmooth.circularColumnScale 1 B 2 (colH c) (fun _ : Fin 1 => q) (fun _ => 2) =
        (ArctanPartlySmooth.zsqrtdToComplex 1 B) ^ (colH c) * (q : ℂ) ^ 2 := by
    intro c
    simp [ArctanPartlySmooth.circularColumnScale, OAI.PiExponent.MatrixArithmetic.columnScale,
      Fin.prod_univ_one]
  have hM00 : M 0 0 = 4 * Complex.I * (q : ℂ) := by
    dsimp only [M]
    rw [hcol 0, hentry 0 0]
    simp only [rowS, colH, Matrix.cons_val_zero, pow_zero, mul_one, one_mul]
    rw [show (Polynomial.C (2 * Complex.I / (q : ℂ)) + Polynomial.X) ^ 2 =
        Polynomial.C ((2 * Complex.I / (q : ℂ)) ^ 2) +
          Polynomial.C (2 * (2 * Complex.I / (q : ℂ))) * Polynomial.X + Polynomial.X ^ 2 by
      simp only [map_pow, map_mul, map_ofNat]; ring]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    field_simp [hqC]
    ring
  have hM10 : M 1 0 = -4 := by
    dsimp only [M]
    rw [hcol 0, hentry 1 0]
    simp only [rowS, colH, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
      pow_zero, mul_one, one_mul]
    rw [show (Polynomial.C (2 * Complex.I / (q : ℂ)) + Polynomial.X) ^ 2 =
        Polynomial.C ((2 * Complex.I / (q : ℂ)) ^ 2) +
          Polynomial.C (2 * (2 * Complex.I / (q : ℂ))) * Polynomial.X + Polynomial.X ^ 2 by
      simp only [map_pow, map_mul, map_ofNat]; ring]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    field_simp [hqC]
    linear_combination 4 * Complex.I_mul_I
  have hM01 : M 0 1 = ArctanPartlySmooth.zsqrtdToComplex 1 A * (-4 + 4 * Complex.I * (q : ℂ)) := by
    dsimp only [M]
    rw [hcol 1, hentry 0 1]
    simp only [rowS, colH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, pow_one]
    rw [show (1 + Polynomial.X : Polynomial ℂ) *
        (Polynomial.C (2 * Complex.I / (q : ℂ)) + Polynomial.X) ^ 2 =
        Polynomial.C ((2 * Complex.I / (q : ℂ)) ^ 2) +
          Polynomial.C ((2 * Complex.I / (q : ℂ)) ^ 2 + 2 * (2 * Complex.I / (q : ℂ))) * Polynomial.X +
          Polynomial.C (2 * (2 * Complex.I / (q : ℂ)) + 1) * Polynomial.X ^ 2 + Polynomial.X ^ 3 by
      simp only [map_add, map_pow, map_mul, map_ofNat, map_one]; ring]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    field_simp [hqC, hBne]
    linear_combination 4 * ArctanPartlySmooth.zsqrtdToComplex 1 A * Complex.I_mul_I
  have hM11 : M 1 1 = ArctanPartlySmooth.zsqrtdToComplex 1 A * (-4) := by
    dsimp only [M]
    rw [hcol 1, hentry 1 1]
    simp only [rowS, colH, Matrix.cons_val_one, Matrix.head_cons, pow_one]
    rw [show (1 + Polynomial.X : Polynomial ℂ) *
        (Polynomial.C (2 * Complex.I / (q : ℂ)) + Polynomial.X) ^ 2 =
        Polynomial.C ((2 * Complex.I / (q : ℂ)) ^ 2) +
          Polynomial.C ((2 * Complex.I / (q : ℂ)) ^ 2 + 2 * (2 * Complex.I / (q : ℂ))) * Polynomial.X +
          Polynomial.C (2 * (2 * Complex.I / (q : ℂ)) + 1) * Polynomial.X ^ 2 + Polynomial.X ^ 3 by
      simp only [map_add, map_pow, map_mul, map_ofNat, map_one]; ring]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    field_simp [hqC, hBne]
    linear_combination 4 * ArctanPartlySmooth.zsqrtdToComplex 1 A * Complex.I_mul_I
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two, hM00, hM10, hM01, hM11]
    simp [A, ArctanPartlySmooth.zsqrtdToComplex]
    ring
  · rintro ⟨w, hw⟩
    have hre : (-32 : ℤ) = 3 * w.re := by
      have := congrArg Zsqrtd.re hw
      simpa [Zsqrtd.mul_re] using this
    omega

/-- Generic `2×2` matrix over `ℤ[i]` with base `b = 2`, one surviving cheap label (`e _ 0 = 0`),
and one expensive label (`e _ 1 = 1`): its determinant is `2`, so `2^1 ∣ det` (as guaranteed by
`supported_power_dvd_det`), while `2^2 ∤ det` — proving a surviving cheap label genuinely defeats
unconditional full-power `b`-divisibility. -/
theorem negative_control_2x2_surviving_cheap_label :
    let e : Fin 2 → Fin 2 → ℕ := fun _ j => if j = 0 then 0 else 1
    let c : Fin 2 → Fin 2 → Zsqrtd (-1) := fun i j => if i = j then 1 else 0
    let v : Fin 2 → Fin 2 → Zsqrtd (-1) := fun j i => if j = i then 1 else 0
    let M : Matrix (Fin 2) (Fin 2) (Zsqrtd (-1)) :=
      fun i => ∑ j, ((2 : Zsqrtd (-1)) ^ e i j * c i j) • v j
    ((2 : Zsqrtd (-1)) ^ 1 ∣ M.det) ∧ ¬ ((2 : Zsqrtd (-1)) ^ 2 ∣ M.det) := by
  intro e c v M
  have hdet : M.det = (2 : Zsqrtd (-1)) := by
    rw [Matrix.det_fin_two]
    simp [M, e, c, v, Fin.sum_univ_two]
  rw [hdet]
  refine ⟨by simp, ?_⟩
  rintro ⟨w, hw⟩
  have hre : (2 : ℤ) = 4 * w.re := by
    have := congrArg Zsqrtd.re hw
    simpa [pow_two] using this
  omega

/-- Explicit `2×2` matrix over `ℤ[i]` with base `b = 2` where both surviving labels are cheap
(`e _ _ = 0`): `det = 1`, so `2 ∤ det`. -/
theorem negative_control_2x2_all_cheap_labels :
    let e : Fin 2 → Fin 2 → ℕ := fun _ _ => 0
    let c : Fin 2 → Fin 2 → Zsqrtd (-1) := fun i j => if i = j then 1 else 0
    let v : Fin 2 → Fin 2 → Zsqrtd (-1) := fun j i => if j = i then 1 else 0
    let M : Matrix (Fin 2) (Fin 2) (Zsqrtd (-1)) :=
      fun i => ∑ j, ((2 : Zsqrtd (-1)) ^ e i j * c i j) • v j
    ¬ ((2 : Zsqrtd (-1)) ∣ M.det) := by
  intro e c v M
  have hdet : M.det = (1 : Zsqrtd (-1)) := by
    rw [Matrix.det_fin_two]
    simp [M, e, c, v, Fin.sum_univ_two]
  rw [hdet]
  rintro ⟨w, hw⟩
  have hre : (1 : ℤ) = 2 * w.re := by
    have := congrArg Zsqrtd.re hw
    simpa using this
  omega

/-! ## 5. Negative sharpness control: threshold `1 + δ` cannot be improved -/

theorem negative_control_sharpness (b : ℕ) (hb : 2 ≤ b) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ¬ ∃ Q : ℕ, ∀ c n : ℕ, 1 ≤ c → Q ≤ c * b ^ n →
      (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ → ∀ p : ℤ,
        ((c * b ^ n : ℕ) : ℝ) ^ (-(1 + δ)) <
          |Real.arctan (1 / 2 : ℝ) - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)| := by
  rintro ⟨Q, hQ⟩
  have hirr : Irrational (Real.arctan (1 / 2 : ℝ)) :=
    ArctanPartlySmooth.irrational_of_finitePrime ArctanPartlySmooth.arctan_half_partlySmooth
  obtain ⟨c, n, p, hc, hq, hco, hle⟩ :=
    ArctanPartlySmooth.fixedBase_sharp_unbounded hirr hb hδ0 hδ1 Q
  exact not_lt_of_ge hle (hQ c n hc hq hco p)

end ArctanPartlySmoothControls
