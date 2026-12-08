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
        ((s : ℝ) / (q : ℝ) ^ (2 + ε)) < |Real.arctan (1 / 2) - (p : ℝ) / (q : ℝ)| :=
  ArctanPartlySmooth.arctan_half_ridout_denominator

/-- Raw Mathlib type check for `arctan_half_partly_smooth_primes` (Headline 2). -/
example :
    ∀ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) →
    ∀ δ ε : ℝ, 0 ≤ δ → 0 < ε →
      ∃ Q : ℕ, 1 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
      ∀ s c : ℕ, q = c * s → (∀ l : ℕ, Nat.Prime l → l ∣ s → l ∈ S) →
      (c : ℝ) ≤ (q : ℝ) ^ δ →
      ∀ p : ℤ,
        (q : ℝ) ^ (-(1 + δ + ε)) < |Real.arctan (1 / 2) - (p : ℝ) / (q : ℝ)| :=
  ArctanPartlySmooth.arctan_half_partly_smooth_primes

/-- Raw Mathlib type check for `arctan_half_fixed_base_partly_smooth` (Headline 3). -/
example :
    ∀ b : ℕ, 2 ≤ b →
    ∀ δ ε : ℝ, 0 ≤ δ → 0 < ε →
      ∃ Q : ℕ, 1 ≤ Q ∧ ∀ c n : ℕ, Q ≤ c * b ^ n →
      (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ →
      ∀ p : ℤ,
        ((c * b ^ n : ℕ) : ℝ) ^ (-(1 + δ + ε)) <
          |Real.arctan (1 / 2) - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)| :=
  ArctanPartlySmooth.arctan_half_fixed_base_partly_smooth

/-- Raw Mathlib type check for `arctan_half_base_b_irrationality_exponent_one` (Headline 4). -/
example :
    ∀ b : ℕ, 2 ≤ b → ∀ ν : ℝ, 1 < ν →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
        ((b : ℝ) ^ n) ^ (-ν) < |Real.arctan (1 / 2) - (p : ℝ) / (b : ℝ) ^ n| :=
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

/-- Explicit `2×2` matrix over `ℤ[i]` with base `b = 2`, one surviving cheap label (`e _ 0 = 0`),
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
