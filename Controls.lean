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

private theorem coeff_zero_C_add_X_sq (z : ℂ) :
    ((Polynomial.C z + Polynomial.X) ^ 2).coeff 0 = z ^ 2 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]; simp

private theorem coeff_one_C_add_X_sq (z : ℂ) :
    ((Polynomial.C z + Polynomial.X) ^ 2).coeff 1 = 2 * z := by
  have h : (Polynomial.C z + Polynomial.X) ^ 2 =
      Polynomial.C (z ^ 2) + Polynomial.C (2 * z) * Polynomial.X + Polynomial.X ^ 2 := by
    simp only [map_pow, map_mul, map_ofNat]; ring
  rw [h]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_C]
  norm_num

private theorem coeff_zero_one_add_X_mul_sq (z : ℂ) :
    ((1 + Polynomial.X) * (Polynomial.C z + Polynomial.X) ^ 2).coeff 0 = z ^ 2 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]; simp

private theorem coeff_one_one_add_X_mul_sq (z : ℂ) :
    ((1 + Polynomial.X) * (Polynomial.C z + Polynomial.X) ^ 2).coeff 1 = z ^ 2 + 2 * z := by
  have h : (1 + Polynomial.X : Polynomial ℂ) * (Polynomial.C z + Polynomial.X) ^ 2 =
      Polynomial.C (z ^ 2) + Polynomial.C (z ^ 2 + 2 * z) * Polynomial.X +
        Polynomial.C (2 * z + 1) * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    simp only [map_add, map_pow, map_mul, map_ofNat, map_one]; ring
  rw [h]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_C]
  norm_num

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
    let rowS : Fin 2 → ℕ := fun r => if r = 0 then 1 else 0
    let colH : Fin 2 → ℕ := fun c => if c = 0 then 0 else 1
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
    simp
  have hM00 : M 0 0 = 2 * (q : ℂ) := by
    dsimp only [M]
    rw [hentry 0 0]
    simp only [rowS, colH, ↓reduceIte, pow_zero, mul_zero, one_mul, coeff_one_C_add_X_sq]
    field_simp [hqC]
  have hM10 : M 1 0 = 1 := by
    dsimp only [M]
    rw [hentry 1 0]
    simp only [rowS, colH, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
      pow_zero, mul_zero, one_mul, coeff_zero_C_add_X_sq]
    field_simp [hqC]
  have hM01 : M 0 1 = (1 + 2 * (q : ℂ)) *
      (ArctanPartlySmooth.zsqrtdToComplex 1 B * ArctanPartlySmooth.zsqrtdToComplex 1 A) := by
    dsimp only [M]
    rw [hentry 0 1]
    simp only [rowS, colH, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
      pow_one, mul_one, coeff_one_one_add_X_mul_sq]
    field_simp [hqC, hBne]
  have hM11 : M 1 1 =
      ArctanPartlySmooth.zsqrtdToComplex 1 B * ArctanPartlySmooth.zsqrtdToComplex 1 A := by
    dsimp only [M]
    rw [hentry 1 1]
    simp only [rowS, colH, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
      pow_one, mul_one, coeff_zero_one_add_X_mul_sq]
    field_simp [hqC, hBne]
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two, hM00, hM10, hM01, hM11]
    simp [A, B, ArctanPartlySmooth.zsqrtdToComplex]
    ring
  · rintro ⟨w, hw⟩
    have hre : (-15 : ℤ) = 2 * w.re := by
      have := congrArg Zsqrtd.re hw
      simpa [Zsqrtd.re_mul] using this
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
    let rowS : Fin 2 → ℕ := fun r => if r = 0 then 1 else 0
    let colH : Fin 2 → ℕ := fun c => if c = 0 then 0 else 1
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
    simp [ArctanPartlySmooth.zsqrtdScale, ArctanPartlySmooth.zsqrtdToComplex]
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
    simp
  have hcol : ∀ c : Fin 2,
      ArctanPartlySmooth.circularColumnScale 1 B 2 (colH c) (fun _ : Fin 1 => q) (fun _ => 2) =
        (ArctanPartlySmooth.zsqrtdToComplex 1 B) ^ (colH c) * (q : ℂ) ^ 2 := by
    intro c
    simp [ArctanPartlySmooth.circularColumnScale, OAI.PiExponent.MatrixArithmetic.columnScale]
  have hM00 : M 0 0 = 4 * Complex.I * (q : ℂ) := by
    dsimp only [M]
    rw [hcol 0, hentry 0 0]
    simp only [rowS, colH, ↓reduceIte, pow_zero, one_mul, coeff_one_C_add_X_sq]
    field_simp [hqC]
    ring
  have hM10 : M 1 0 = -4 := by
    dsimp only [M]
    rw [hcol 0, hentry 1 0]
    simp only [rowS, colH, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
      pow_zero, one_mul, coeff_zero_C_add_X_sq]
    field_simp [hqC]
    linear_combination 4 * Complex.I_mul_I
  have hM01 : M 0 1 = ArctanPartlySmooth.zsqrtdToComplex 1 A * (-4 + 4 * Complex.I * (q : ℂ)) := by
    dsimp only [M]
    rw [hcol 1, hentry 0 1]
    simp only [rowS, colH, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
      pow_one, coeff_one_one_add_X_mul_sq]
    field_simp [hqC, hBne]
    linear_combination 4 * ArctanPartlySmooth.zsqrtdToComplex 1 A * Complex.I_mul_I
  have hM11 : M 1 1 = ArctanPartlySmooth.zsqrtdToComplex 1 A * (-4) := by
    dsimp only [M]
    rw [hcol 1, hentry 1 1]
    simp only [rowS, colH, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
      pow_one, coeff_zero_one_add_X_mul_sq]
    field_simp [hqC, hBne]
    linear_combination 4 * ArctanPartlySmooth.zsqrtdToComplex 1 A * Complex.I_mul_I
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two, hM00, hM10, hM01, hM11]
    simp [A, ArctanPartlySmooth.zsqrtdToComplex]
    ring
  · rintro ⟨w, hw⟩
    have hre : (-32 : ℤ) = 3 * w.re := by
      have := congrArg Zsqrtd.re hw
      simpa [Zsqrtd.re_mul] using this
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
    simp [M, e, c, v]
  rw [hdet]
  refine ⟨by simp, ?_⟩
  rintro ⟨w, hw⟩
  have hre : (2 : ℤ) = 4 * w.re := by
    have := congrArg Zsqrtd.re hw
    simpa [pow_two, Zsqrtd.re_mul] using this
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
    simp [M, e, c, v]
  rw [hdet]
  rintro ⟨w, hw⟩
  have hre : (1 : ℤ) = 2 * w.re := by
    have := congrArg Zsqrtd.re hw
    simpa [Zsqrtd.re_mul] using this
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


/-! ## 6. Imaginary-quadratic angle statements and controls -/

section QuadraticAngles

open ArctanPartlySmooth

section Arctan

variable {d : ℕ} (hd : 1 ≤ d) (q : ℚ) (hq0 : q ≠ 0)
  (h₁ : q ^ 2 * d ≠ 1) (h₃ : q ^ 2 * d ≠ 3) (h₁₃ : 3 * (q ^ 2 * d) ≠ 1)

include hd hq0 h₁ h₃ h₁₃

example :
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, ∀ m : ℕ, Q ≤ m → ∀ p : ℤ,
        ((∏ ℓ ∈ S.filter Nat.Prime, ℓ ^ m.factorization ℓ : ℕ) : ℝ) *
          (m : ℝ) ^ (-(2 + ε)) < |Real.arctan ((q : ℝ) * Real.sqrt d) / Real.sqrt d - (p : ℝ) / m| :=
  ridout_arctan_quadratic hd q hq0 h₁ h₃ h₁₃

example :
    ∀ S : Finset ℕ, ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, ∀ m : ℕ, Q ≤ m →
        ((m / (∏ ℓ ∈ S.filter Nat.Prime, ℓ ^ m.factorization ℓ) : ℕ) : ℝ) ≤ (m : ℝ) ^ δ →
        ∀ p : ℤ, (m : ℝ) ^ (-ν) < |Real.arctan ((q : ℝ) * Real.sqrt d) / Real.sqrt d - (p : ℝ) / m| :=
  finitePrime_arctan_quadratic hd q hq0 h₁ h₃ h₁₃

example (b : ℕ) (hb : 2 ≤ b) :
    ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, ∀ c n : ℕ, 1 ≤ c → Q ≤ c * b ^ n →
        (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ → ∀ p : ℤ,
        ((c * b ^ n : ℕ) : ℝ) ^ (-ν) <
          |Real.arctan ((q : ℝ) * Real.sqrt d) / Real.sqrt d - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)| :=
  fixedBase_arctan_quadratic hd q hq0 h₁ h₃ h₁₃ hb

end Arctan

section Arccos

variable {d : ℕ} (hd : 1 ≤ d) (r t : ℚ) (hr : |r| < 1)
  (hr0 : r ≠ 0) (hrhalf : r ^ 2 ≠ 1 / 4) (hmatch : 1 - r ^ 2 = d * t ^ 2)

include hd hr hr0 hrhalf hmatch

example :
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, ∀ m : ℕ, Q ≤ m → ∀ p : ℤ,
        ((∏ ℓ ∈ S.filter Nat.Prime, ℓ ^ m.factorization ℓ : ℕ) : ℝ) *
          (m : ℝ) ^ (-(2 + ε)) < |Real.arccos (r : ℝ) / Real.sqrt d - (p : ℝ) / m| :=
  ridout_arccos_quadratic hd r t hr hr0 hrhalf hmatch

example :
    ∀ S : Finset ℕ, ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, ∀ m : ℕ, Q ≤ m →
        ((m / (∏ ℓ ∈ S.filter Nat.Prime, ℓ ^ m.factorization ℓ) : ℕ) : ℝ) ≤ (m : ℝ) ^ δ →
        ∀ p : ℤ, (m : ℝ) ^ (-ν) < |Real.arccos (r : ℝ) / Real.sqrt d - (p : ℝ) / m| :=
  finitePrime_arccos_quadratic hd r t hr hr0 hrhalf hmatch

example (b : ℕ) (hb : 2 ≤ b) :
    ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, ∀ c n : ℕ, 1 ≤ c → Q ≤ c * b ^ n →
        (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ → ∀ p : ℤ,
        ((c * b ^ n : ℕ) : ℝ) ^ (-ν) <
          |Real.arccos (r : ℝ) / Real.sqrt d - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)| :=
  fixedBase_arccos_quadratic hd r t hr hr0 hrhalf hmatch hb

end Arccos

section Arcsin

variable {d : ℕ} (hd : 1 ≤ d) (r t : ℚ) (hr : |r| < 1)
  (hr0 : r ≠ 0) (hrhalf : r ^ 2 ≠ 1 / 4) (hmatch : 1 - r ^ 2 = d * t ^ 2)

include hd hr hr0 hrhalf hmatch

example :
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, ∀ m : ℕ, Q ≤ m → ∀ p : ℤ,
        ((∏ ℓ ∈ S.filter Nat.Prime, ℓ ^ m.factorization ℓ : ℕ) : ℝ) *
          (m : ℝ) ^ (-(2 + ε)) < |Real.arcsin (r : ℝ) / Real.sqrt d - (p : ℝ) / m| :=
  ridout_arcsin_quadratic hd r t hr hr0 hrhalf hmatch

example :
    ∀ S : Finset ℕ, ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, ∀ m : ℕ, Q ≤ m →
        ((m / (∏ ℓ ∈ S.filter Nat.Prime, ℓ ^ m.factorization ℓ) : ℕ) : ℝ) ≤ (m : ℝ) ^ δ →
        ∀ p : ℤ, (m : ℝ) ^ (-ν) < |Real.arcsin (r : ℝ) / Real.sqrt d - (p : ℝ) / m| :=
  finitePrime_arcsin_quadratic hd r t hr hr0 hrhalf hmatch

example (b : ℕ) (hb : 2 ≤ b) :
    ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, ∀ c n : ℕ, 1 ≤ c → Q ≤ c * b ^ n →
        (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ → ∀ p : ℤ,
        ((c * b ^ n : ℕ) : ℝ) ^ (-ν) <
          |Real.arcsin (r : ℝ) / Real.sqrt d - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)| :=
  fixedBase_arcsin_quadratic hd r t hr hr0 hrhalf hmatch hb

end Arcsin

example {d : ℕ} (hd : 1 ≤ d) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : a ^ 2 * (d : ℤ) ≠ b ^ 2) (h₃ : a ^ 2 * (d : ℤ) ≠ 3 * b ^ 2)
    (h₁₃ : 3 * (a ^ 2 * (d : ℤ)) ≠ b ^ 2) (N : ℕ) (hN : 0 < N) :
    (zsqrtdToComplex d ⟨b, a⟩ / zsqrtdToComplex d ⟨b, -a⟩) ^ N ≠ 1 :=
  quadratic_unit_not_root_of_unity hd ha hb h₁ h₃ h₁₃ N hN

example {d : ℕ} {a k : ℤ} {b : ℕ}
    (hb : 0 < b) (hk : 0 < k) (hr : |(a : ℝ) / b| < 1)
    (hmatch : (b : ℤ) ^ 2 - a ^ 2 = (d : ℤ) * k ^ 2) :
    Complex.exp (2 * Complex.I * (Real.arcsin ((a : ℝ) / b) : ℂ)) =
      zsqrtdToComplex d ⟨-a, k⟩ / zsqrtdToComplex d ⟨a, k⟩ :=
  exp_two_mul_I_arcsin hb hk hr hmatch

example : DenominatorRidoutBound (Real.arctan (Real.sqrt 2) / Real.sqrt 2) := by
  simpa using ridout_arctan_quadratic (d := 2)
    (by decide) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : DenominatorRidoutBound (Real.arccos (1 / 3) / Real.sqrt 2) := by
  simpa using ridout_arccos_quadratic (d := 2)
    (by decide) (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : DenominatorRidoutBound (Real.arcsin (1 / 3) / Real.sqrt 2) := by
  simpa using ridout_arcsin_quadratic (d := 2)
    (by decide) (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example :
    Complex.exp (2 * Complex.I * (Real.arcsin (1 / 3) : ℂ)) =
      zsqrtdToComplex 2 ⟨-1, 2⟩ / zsqrtdToComplex 2 ⟨1, 2⟩ := by
  simpa using exp_two_mul_I_arcsin (d := 2) (a := 1) (k := 2) (b := 3)
    (by decide) (by decide) (by norm_num) (by norm_num)

example : DenominatorRidoutBound (Real.arccos (-(1 / 3)) / Real.sqrt 2) := by
  simpa using ridout_arccos_quadratic (d := 2)
    (by decide) (-(1 / 3)) (-(2 / 3)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : DenominatorRidoutBound (Real.arccos (3 / 4) / Real.sqrt 7) := by
  simpa using ridout_arccos_quadratic (d := 7)
    (by decide) (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : DenominatorRidoutBound (Real.arccos (1 / 4) / Real.sqrt 15) := by
  simpa using ridout_arccos_quadratic (d := 15)
    (by decide) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : DenominatorRidoutBound (Real.arctan (2 * Real.sqrt 3) / Real.sqrt 3) := by
  simpa using ridout_arctan_quadratic (d := 3)
    (by decide) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- A nonsquarefree field parameter is allowed when the same radical is used throughout.
example : DenominatorRidoutBound (Real.arccos (1 / 3) / Real.sqrt 8) := by
  simpa using ridout_arccos_quadratic (d := 8)
    (by decide) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Each arctangent torsion equality is realized, in the Gaussian and Eisenstein cases.
example : (1 : ℚ) ^ 2 * 1 = 1 ∧ (1 : ℚ) ^ 2 * 3 = 3 ∧
    3 * ((1 / 3 : ℚ) ^ 2 * 3) = 1 := by norm_num

example : Real.arctan 1 = Real.pi / 4 := Real.arctan_one

example : Real.arctan (Real.sqrt 3) / Real.sqrt 3 = Real.pi / (3 * Real.sqrt 3) := by
  rw [Real.arctan_sqrt_three, div_div]

example : Real.arctan ((1 / 3) * Real.sqrt 3) / Real.sqrt 3 =
    Real.pi / (6 * Real.sqrt 3) := by
  have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
  rw [show (1 / 3) * Real.sqrt 3 = (Real.sqrt 3)⁻¹ by
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)],
    Real.arctan_inv_sqrt_three, div_div]

-- The endpoints and zero are outside the stated domain, including π / √3 at r = -1.
example : (¬ |(-1 : ℚ)| < 1) ∧ (¬ |(1 : ℚ)| < 1) ∧
    ¬ (0 : ℚ) ≠ 0 := by norm_num

example : Real.arccos (-1) / Real.sqrt 3 = Real.pi / Real.sqrt 3 := by
  rw [Real.arccos_neg_one]

example : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]

example : ((1 / 2 : ℚ) ^ 2 = 1 / 4) ∧ ((-(1 / 2) : ℚ) ^ 2 = 1 / 4) ∧
    1 - (1 / 2 : ℚ) ^ 2 = 3 * (1 / 2 : ℚ) ^ 2 := by norm_num

-- Specialize δ = 0 for a pure-smooth denominator family and a pure base-power family.
example (S : Finset ℕ) (ν : ℝ) (hν : 1 < ν) :
    ∃ Q : ℕ, ∀ m : ℕ, 0 < m → Q ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ m → p ∈ S) → ∀ a : ℤ,
        (m : ℝ) ^ (-ν) < |Real.arcsin (1 / 3) / Real.sqrt 2 - (a : ℝ) / m| := by
  have h : FinitePrimeLowerBound (Real.arcsin (1 / 3) / Real.sqrt 2) := by
    simpa using finitePrime_arcsin_quadratic (d := 2)
      (by decide) (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Q, hQ⟩ := h S 0 ν le_rfl zero_le_one (by simpa using hν)
  refine ⟨Q, fun m hm hlarge hs a => hQ m hlarge ?_ a⟩
  rw [cofactorPart_eq_one_of_primeFactors_subset hm (fun p hp =>
    hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))]
  simp

example (b : ℕ) (hb : 2 ≤ b) (ν : ℝ) (hν : 1 < ν) :
    ∃ Q : ℕ, ∀ n : ℕ, Q ≤ b ^ n → ∀ p : ℤ,
      ((b ^ n : ℕ) : ℝ) ^ (-ν) < |Real.arccos (1 / 3) / Real.sqrt 2 - (p : ℝ) / (b : ℝ) ^ n| := by
  have h : FixedBaseLowerBound (Real.arccos (1 / 3) / Real.sqrt 2) b := by
    simpa using fixedBase_arccos_quadratic (d := 2)
      (by decide) (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb
  obtain ⟨Q, hQ⟩ := h 0 ν le_rfl zero_le_one (by simpa using hν)
  refine ⟨Q, fun n hn p => ?_⟩
  simpa using hQ 1 n le_rfl (by simpa using hn) (by simp) p

example (b : ℕ) (hb : 2 ≤ b) :
    baseExponent b (Real.arctan (Real.sqrt 2) / Real.sqrt 2) = 1 := by
  apply baseExponent_eq_one _ hb
  simpa using finitePrime_arctan_quadratic (d := 2)
    (by decide) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end QuadraticAngles

end ArctanPartlySmoothControls
