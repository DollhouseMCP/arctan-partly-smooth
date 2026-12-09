import ArctanPartlySmooth.Assembly
import ArctanPartlySmooth.FinitePrimes

/-! # Denominator bounds for normalized imaginary-quadratic angles -/

set_option autoImplicit false

namespace ArctanPartlySmooth

private theorem fixedBase_of_angle {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    {A B : Zsqrtd (-(d : ℤ))} (hA : A ≠ 0) (hB : B ≠ 0)
    (hexp : Complex.exp (2 * Complex.I * (θ : ℂ)) =
      zsqrtdToComplex d A / zsqrtdToComplex d B)
    (hrou : ∀ N : ℕ, 0 < N → (zsqrtdToComplex d A / zsqrtdToComplex d B) ^ N ≠ 1)
    {b : ℕ} (hb : 2 ≤ b) : FixedBaseLowerBound (θ / Real.sqrt d) b := by
  have hs : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_le_iff.mp hd : (0 : ℝ) < d)).ne'
  apply fixedBase_moving_centre hd hA hB _ hrou hb
  rw [zsqrtdToComplex_scale, Complex.ofReal_div, ← hexp]
  congr 1
  field_simp

section Arctan

variable {d : ℕ} (hd : 1 ≤ d) (q : ℚ) (hq0 : q ≠ 0)
  (h₁ : q ^ 2 * d ≠ 1) (h₃ : q ^ 2 * d ≠ 3) (h₁₃ : 3 * (q ^ 2 * d) ≠ 1)

include hd hq0 h₁ h₃ h₁₃

/-- Fixed-base partly smooth bound for the normalized arctangent. -/
theorem fixedBase_arctan_quadratic {b : ℕ} (hb : 2 ≤ b) :
    FixedBaseLowerBound (Real.arctan ((q : ℝ) * Real.sqrt d) / Real.sqrt d) b := by
  have hm : 0 < q.den := q.pos
  have hmQ : (q.den : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmZ : (q.den : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcoord (c : ℤ) : (⟨(q.den : ℤ), c⟩ : Zsqrtd (-(d : ℤ))) ≠ 0 :=
    fun h => hmZ (congrArg Zsqrtd.re h)
  have hq : (q : ℝ) * Real.sqrt d = (q.num : ℝ) * Real.sqrt d / (q.den : ℝ) := by
    rw [Rat.cast_def, div_mul_eq_mul_div]
  have hscale : (q.num : ℚ) ^ 2 * d = (q ^ 2 * d) * (q.den : ℚ) ^ 2 := by
    rw [show q ^ 2 = ((q.num : ℚ) / q.den) ^ 2 by rw [Rat.num_div_den], div_pow]
    field_simp
  refine fixedBase_of_angle hd (hcoord q.num) (hcoord (-q.num))
    (by rw [hq]; exact exp_two_mul_I_arctan hd q.num hm)
    (quadratic_unit_not_root_of_unity hd (Rat.num_ne_zero.mpr hq0) hmZ ?_ ?_ ?_) hb
  · intro h
    have hQ : (q.num : ℚ) ^ 2 * d = (q.den : ℚ) ^ 2 := by exact_mod_cast h
    rw [hscale] at hQ
    exact h₁ (mul_right_cancel₀ (pow_ne_zero 2 hmQ) (by simpa only [one_mul] using hQ))
  · intro h
    have hQ : (q.num : ℚ) ^ 2 * d = 3 * (q.den : ℚ) ^ 2 := by exact_mod_cast h
    exact h₃ (mul_right_cancel₀ (pow_ne_zero 2 hmQ) (hscale.symm.trans hQ))
  · intro h
    have hQ : 3 * ((q.num : ℚ) ^ 2 * d) = (q.den : ℚ) ^ 2 := by exact_mod_cast h
    rw [hscale, ← mul_assoc] at hQ
    exact h₁₃ (mul_right_cancel₀ (pow_ne_zero 2 hmQ) (by simpa only [one_mul] using hQ))

theorem finitePrime_arctan_quadratic :
    FinitePrimeLowerBound (Real.arctan ((q : ℝ) * Real.sqrt d) / Real.sqrt d) :=
  finitePrime_of_fixedBase fun _ hb => fixedBase_arctan_quadratic hd q hq0 h₁ h₃ h₁₃ hb

theorem ridout_arctan_quadratic :
    DenominatorRidoutBound (Real.arctan ((q : ℝ) * Real.sqrt d) / Real.sqrt d) :=
  denominatorRidout_of_finitePrime (finitePrime_arctan_quadratic hd q hq0 h₁ h₃ h₁₃)

end Arctan

section Arccos

variable {d : ℕ} (hd : 1 ≤ d) (r t : ℚ) (hr : |r| < 1)
  (hr0 : r ≠ 0) (hrhalf : r ^ 2 ≠ 1 / 4) (hmatch : 1 - r ^ 2 = d * t ^ 2)

include hd hr hr0 hrhalf hmatch

/-- The positive half-angle parameter is `|t| / (1 + r)` when `1 - r² = d t²`. -/
theorem finitePrime_arccos_quadratic :
    FinitePrimeLowerBound (Real.arccos (r : ℝ) / Real.sqrt d) := by
  have hrlo := (abs_lt.mp hr).1
  have hrhi := (abs_lt.mp hr).2
  have hp : 0 < 1 + r := by linarith
  have ht : t ≠ 0 := by
    intro h
    rw [h] at hmatch
    simp at hmatch
    nlinarith [mul_pos (sub_pos.mpr hrhi) hp]
  let q : ℚ := |t| / (1 + r)
  have hq : 0 < q := div_pos (abs_pos.mpr ht) hp
  have hsq : (q ^ 2 * d) * (1 + r) = 1 - r := by
    dsimp [q]
    rw [div_pow, sq_abs]
    field_simp [hp.ne']
    linear_combination -hmatch
  have hangle : Real.arccos (r : ℝ) = 2 * Real.arctan ((q : ℝ) * Real.sqrt d) := by
    let x : ℝ := (q : ℝ) * Real.sqrt d
    have hx : 0 ≤ x := mul_nonneg (by exact_mod_cast hq.le) (Real.sqrt_nonneg _)
    have hx2 : x ^ 2 = ((q ^ 2 * d : ℚ) : ℝ) := by
      simp [x, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hreal : x ^ 2 * (1 + (r : ℝ)) = 1 - (r : ℝ) := by
      rw [hx2]
      exact_mod_cast hsq
    have hcos : Real.cos (2 * Real.arctan x) = (r : ℝ) := by
      rw [Real.cos_two_mul, Real.cos_sq_arctan]
      have hden : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp
      nlinarith only [hreal]
    rw [← hcos, Real.arccos_cos]
    · exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr hx)
    · linarith [Real.arctan_lt_pi_div_two x]
  have h₁ : q ^ 2 * d ≠ 1 := by
    intro h
    rw [h] at hsq
    exact hr0 (by linarith)
  have h₃ : q ^ 2 * d ≠ 3 := by
    intro h
    rw [h] at hsq
    exact hrhalf (by nlinarith [show r = -(1/2) by linarith])
  have h₁₃ : 3 * (q ^ 2 * d) ≠ 1 := by
    intro h
    rw [show q ^ 2 * d = 1 / 3 by linarith] at hsq
    exact hrhalf (by nlinarith [show r = 1/2 by linarith])
  rw [hangle, mul_div_assoc]
  exact_mod_cast finitePrime_mul_rat (finitePrime_arctan_quadratic hd q hq.ne' h₁ h₃ h₁₃)
    2 (by norm_num)

theorem fixedBase_arccos_quadratic {b : ℕ} (hb : 2 ≤ b) :
    FixedBaseLowerBound (Real.arccos (r : ℝ) / Real.sqrt d) b :=
  fixedBase_of_finitePrime (finitePrime_arccos_quadratic hd r t hr hr0 hrhalf hmatch) hb

theorem ridout_arccos_quadratic :
    DenominatorRidoutBound (Real.arccos (r : ℝ) / Real.sqrt d) :=
  denominatorRidout_of_finitePrime (finitePrime_arccos_quadratic hd r t hr hr0 hrhalf hmatch)

end Arccos

/-- The principal arcsine gives the indicated ratio when the positive cosine
has the form `k * √d / b`. Taking `k > 0` fixes the sign of the radical. -/
theorem exp_two_mul_I_arcsin {d : ℕ} {a k : ℤ} {b : ℕ}
    (hb : 0 < b) (hk : 0 < k) (hr : |(a : ℝ) / b| < 1)
    (hmatch : (b : ℤ) ^ 2 - a ^ 2 = (d : ℤ) * k ^ 2) :
    Complex.exp (2 * Complex.I * (Real.arcsin ((a : ℝ) / b) : ℂ)) =
      zsqrtdToComplex d ⟨-a, k⟩ / zsqrtdToComplex d ⟨a, k⟩ := by
  let θ := Real.arcsin ((a : ℝ) / b)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk.le
  have hmatchR : (b : ℝ) ^ 2 - (a : ℝ) ^ 2 = (d : ℝ) * (k : ℝ) ^ 2 := by
    exact_mod_cast hmatch
  have hsin : Real.sin θ = (a : ℝ) / b :=
    Real.sin_arcsin (abs_lt.mp hr).1.le (abs_lt.mp hr).2.le
  have hcos : Real.cos θ = (k : ℝ) * Real.sqrt d / b := by
    dsimp only [θ]
    rw [Real.cos_arcsin, ← Real.sqrt_sq
      (div_nonneg (mul_nonneg hkR (Real.sqrt_nonneg d)) hbR.le)]
    congr 1
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    field_simp
    linarith only [hmatchR]
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  let z : ℂ := (θ : ℂ) * Complex.I
  have hplus : ((b : ℂ) * Complex.I) * Complex.exp z = zsqrtdToComplex d ⟨-a, k⟩ := by
    dsimp only [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin,
      zsqrtdToComplex_apply]
    push_cast
    field_simp
    linear_combination (a : ℂ) * Complex.I_mul_I
  have hminus : ((b : ℂ) * Complex.I) * Complex.exp (-z) = zsqrtdToComplex d ⟨a, k⟩ := by
    rw [show -z = ((-θ : ℝ) : ℂ) * Complex.I by simp [z], Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos, hsin,
      zsqrtdToComplex_apply]
    push_cast
    field_simp
    linear_combination -(a : ℂ) * Complex.I_mul_I
  rw [show 2 * Complex.I * (θ : ℂ) = z - (-z) by dsimp [z]; ring,
    Complex.exp_sub, ← hplus, ← hminus, mul_div_mul_left _ _ (mul_ne_zero hbC Complex.I_ne_zero)]

private theorem rat_sq_ne_prime {p : ℕ} (hp : Nat.Prime p) (x : ℚ) : x ^ 2 ≠ p := by
  intro h
  exact hp.not_isSquare (Rat.isSquare_natCast_iff.mp ⟨x, by simpa [sq] using h.symm⟩)

/-- The original Gaussian endpoint is the `d = 1` instance. -/
theorem fixedBase_arctan (q : ℚ) (hq0 : q ≠ 0) (hq1 : |q| ≠ 1) {b : ℕ} (hb : 2 ≤ b) :
    FixedBaseLowerBound (Real.arctan (q : ℝ)) b := by
  have h₁ : q ^ 2 ≠ 1 := by
    intro h
    exact hq1 (by simpa using (sq_eq_sq_iff_abs_eq_abs q 1).mp (by simpa using h))
  have h₁₃ : 3 * q ^ 2 ≠ 1 := by
    intro h
    apply rat_sq_ne_prime Nat.prime_three (3 * q)
    calc
      (3 * q) ^ 2 = 3 * (3 * q ^ 2) := by ring
      _ = (3 : ℚ) := by rw [h, mul_one]
  simpa using fixedBase_arctan_quadratic (d := 1) le_rfl q hq0
    (by simpa using h₁) (by simpa using rat_sq_ne_prime Nat.prime_three q)
    (by simpa using h₁₃) hb

section Arcsin

variable {d : ℕ} (hd : 1 ≤ d) (r t : ℚ) (hr : |r| < 1)
  (hr0 : r ≠ 0) (hrhalf : r ^ 2 ≠ 1 / 4) (hmatch : 1 - r ^ 2 = d * t ^ 2)

include hd hr hr0 hrhalf hmatch

/-- For `1 - r² = d t²`, the principal arcsine has tangent `r / (√d |t|)`. -/
theorem finitePrime_arcsin_quadratic :
    FinitePrimeLowerBound (Real.arcsin (r : ℝ) / Real.sqrt d) := by
  have hdQ : (0 : ℚ) < d := by exact_mod_cast Nat.succ_le_iff.mp hd
  have hpos : 0 < 1 - r ^ 2 := by
    have ⟨hlo, hhi⟩ := abs_lt.mp hr
    nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < 1 + r by linarith)]
  have ht : t ≠ 0 := by
    intro h
    rw [hmatch, h] at hpos
    simp at hpos
  have habs : 0 < |t| := abs_pos.mpr ht
  let q : ℚ := r / (d * |t|)
  have hsq : (q ^ 2 * d) * (1 - r ^ 2) = r ^ 2 := by
    rw [hmatch]
    dsimp [q]
    rw [div_pow, mul_pow, sq_abs]
    field_simp [hdQ.ne', ht]
  have hroot : Real.sqrt (1 - (r : ℝ) ^ 2) = Real.sqrt d * (|t| : ℚ) := by
    have hR : 1 - (r : ℝ) ^ 2 = (d : ℝ) * (t : ℝ) ^ 2 := by exact_mod_cast hmatch
    rw [hR, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq_eq_abs, Rat.cast_abs]
  have hangle : Real.arcsin (r : ℝ) = Real.arctan ((q : ℝ) * Real.sqrt d) := by
    have hrR : |(r : ℝ)| < 1 := by exact_mod_cast hr
    rw [← Real.arctan_tan (Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hrR).1)
      (Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hrR).2), Real.tan_arcsin, hroot]
    congr 1
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hdQ)
    have htR : (0 : ℝ) < (|t| : ℚ) := by exact_mod_cast habs
    have hdR : (0 : ℝ) < d := by exact_mod_cast hdQ
    dsimp [q]
    push_cast
    field_simp
    rw [Real.sq_sqrt hdR.le]
  have h₁ : q ^ 2 * d ≠ 1 := by
    intro h
    rw [h] at hsq
    exact rat_sq_ne_prime Nat.prime_two (2 * r) (by norm_num; nlinarith)
  have h₃ : q ^ 2 * d ≠ 3 := by
    intro h
    rw [h] at hsq
    exact rat_sq_ne_prime Nat.prime_three (2 * r) (by norm_num; nlinarith)
  have h₁₃ : 3 * (q ^ 2 * d) ≠ 1 := by
    intro h
    rw [show q ^ 2 * d = 1 / 3 by linarith] at hsq
    exact hrhalf (by linarith)
  rw [hangle]
  exact finitePrime_arctan_quadratic hd q (div_ne_zero hr0 (mul_ne_zero hdQ.ne' habs.ne'))
    h₁ h₃ h₁₃

theorem fixedBase_arcsin_quadratic {b : ℕ} (hb : 2 ≤ b) :
    FixedBaseLowerBound (Real.arcsin (r : ℝ) / Real.sqrt d) b :=
  fixedBase_of_finitePrime (finitePrime_arcsin_quadratic hd r t hr hr0 hrhalf hmatch) hb

theorem ridout_arcsin_quadratic :
    DenominatorRidoutBound (Real.arcsin (r : ℝ) / Real.sqrt d) :=
  denominatorRidout_of_finitePrime (finitePrime_arcsin_quadratic hd r t hr hr0 hrhalf hmatch)

end Arcsin

end ArctanPartlySmooth
