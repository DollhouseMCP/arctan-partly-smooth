-- Adapted from vendor/rational_log/RationalLogAsymptotic.lean (Apache-2.0)
-- for arbitrary imaginary-quadratic circular-logarithm centres `ω = 2 √(-d) ξ`, `exp ω = φ A / φ B`.
import RationalLogAsymptotic
import ArctanPartlySmooth.Rows

/-!
# Analytic upper bound for the circular-logarithm selected minor

Establishes `circular_minor_analytic_bound` at arbitrary `d ≥ 1`, `ξ : ℝ`,
`ω = (2 √d i) * ξ`, and `α = φ A / φ B` satisfying `Complex.exp ω = α`,
reusing the vendored `RationalLogOAI017` and `OAI.PiExponent` collision machinery.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter OAI.PiExponent

namespace ArctanPartlySmooth.Analytic

/-- Literal finite analytic data for a real target `ξ` with imaginary-quadratic
centre `ω = (2 √d i) * ξ` and multiplicative base `α = φ A / φ B`. -/
structure CircularData (d : ℕ) (ξ : ℝ) (A B : Zsqrtd (-(d : ℤ))) (nu : ℝ) where
  d_pos : 1 ≤ d
  B_ne : B ≠ 0
  exp_eq : Complex.exp (zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ)) =
    zsqrtdToComplex d A / zsqrtdToComplex d B
  m : ℕ
  K : ℕ
  K_pos : 1 ≤ K
  w0 : ℚ
  v0 : ℚ
  theta : ℚ
  A_param : ℚ
  w0_pos : 0 < (w0 : ℝ)
  v0_pos : 0 < (v0 : ℝ)
  theta_pos : 0 < (theta : ℝ)
  A_pos : 0 < (A_param : ℝ)
  eta : ℝ
  F0 : ℝ
  wstar : ℝ
  R0 : ℝ
  eta_pos : 0 < eta
  F0_pos : 0 < F0
  wstar_pos : 0 < wstar
  R0_pos : 0 < R0
  p : Fin m → ℤ
  q : Fin m → ℕ
  q_two_le : ∀ i, 2 ≤ q i
  approximations : ∀ i, |ξ - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-nu)
  wstar_lower : ∀ i, wstar ≤ MatrixArithmetic.logWeights q i
  radius_budget : 4 * (‖zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ)‖ + 1) ≤ R0

noncomputable def collisionConstant : ℝ := Real.log 2 / 4

theorem collisionConstant_pos : 0 < collisionConstant :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

section FixedData

variable {d : ℕ} {ξ : ℝ} {A B : Zsqrtd (-(d : ℤ))} {nu : ℝ}

abbrev Row (a : CircularData d ξ A B nu) (H : ℝ) :=
  InterpolationMatrix.Row a.K a.v0 a.theta (MatrixArithmetic.logWeights a.q) H

abbrev Column (a : CircularData d ξ A B nu) (H : ℝ) :=
  InterpolationMatrix.Column a.w0 (MatrixArithmetic.logWeights a.q) H

noncomputable def omega (a : CircularData d ξ A B nu) : ℂ :=
  zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ)

noncomputable def alpha (a : CircularData d ξ A B nu) : ℂ :=
  zsqrtdToComplex d A / zsqrtdToComplex d B

noncomputable def circularCenters (a : CircularData d ξ A B nu) : Fin a.m → ℂ :=
  fun i => zsqrtdToComplex d (zsqrtdScale d) * (a.p i : ℂ) / (a.q i : ℂ)

noncomputable def fixedWeights (a : CircularData d ξ A B nu) : Fin a.m → ℝ :=
  MatrixArithmetic.logWeights a.q

noncomputable def actualMean (a : CircularData d ξ A B nu) (H : ℝ) : ℝ :=
  MatrixArithmetic.meanRowWeight a.K a.v0 a.theta a.q H

noncomputable def actualRowCount (a : CircularData d ξ A B nu) (H : ℝ) : ℕ :=
  Fintype.card (Row a H)

noncomputable def lowIndexCount (a : CircularData d ξ A B nu) (H : ℝ) : ℕ :=
  (realWeightedSimplex (MatrixArithmetic.logWeights a.q) ((a.A_param : ℝ) * H)).card

noncomputable def collisionRate (a : CircularData d ξ A B nu) (H : ℝ) : ℝ :=
  collisionConstant * a.eta ^ 2 * (actualRowCount a H : ℝ) / (H * (lowIndexCount a H : ℝ))

noncomputable def collisionLimit (a : CircularData d ξ A B nu) : ℝ :=
  collisionConstant * (a.eta ^ 2 * (a.K : ℝ) * (a.theta : ℝ) ^ a.m /
    (((a.m : ℝ) + 1) * (a.v0 : ℝ) * (a.A_param : ℝ) ^ a.m))

noncomputable def translationError (a : CircularData d ξ A B nu) : ℝ :=
  nu / a.F0 + Real.log 2 / a.v0 +
    (Real.log 4 + Real.log (2 * Real.sqrt d * (a.K : ℝ)) + nu) / a.wstar

noncomputable def holomorphicError (a : CircularData d ξ A B nu) : ℝ :=
  (a.R0 * a.K) / a.w0 + Real.log (2 * (a.R0 * a.K)) / a.wstar + Real.log 2 / a.v0

noncomputable def analyticError (a : CircularData d ξ A B nu) : ℝ :=
  translationError a + holomorphicError a

abbrev Transverse (a : CircularData d ξ A B nu) (H : ℝ) :=
  ↥(MatrixTranslation.transverseIndices (fixedWeights a) H)

noncomputable def beta (a : CircularData d ξ A B nu) {H : ℝ} (r : Row a H) : Fin a.m →₀ ℕ :=
  InterpolationMatrix.exponentVector (fun i => r.2.1 i.succ)

abbrev RowChoice (a : CircularData d ξ A B nu) (H : ℝ) (r : Row a H) :=
  RowTranslation.RowChoices (MatrixTranslation.transverseIndices (fixedWeights a) H)
    (beta a r) (r.2.1 0)

abbrev ChoiceFamily (a : CircularData d ξ A B nu) (H : ℝ) :=
  ∀ r : Row a H, RowChoice a H r

noncomputable def indexWeight (a : CircularData d ξ A B nu) {H : ℝ} (t : Transverse a H) : ℝ :=
  MatrixTranslationBounds.weight (fixedWeights a) (fun i => t.1 i)

noncomputable def rowWeight (a : CircularData d ξ A B nu) {H : ℝ} (r : Row a H) : ℝ :=
  MatrixTranslationBounds.weight (fixedWeights a) (fun i => beta a r i)

noncomputable def choiceScalar (a : CircularData d ξ A B nu) {H : ℝ}
    (r : Row a H) (t : RowChoice a H r) : ℂ :=
  RowTranslation.rowScalar
    (fun i => (r.1.val : ℂ) * (circularCenters a i - omega a))
    (fun i => RowTranslation.tail
      (MatrixArithmetic.truncationOrders a.q a.F0 a.v0 i) (PowerSeries.log ℂ))
    (beta a r) t.1.1 t.2.1 t.2.2

noncomputable def choiceMatrix (a : CircularData d ξ A B nu) {H : ℝ}
    (selection : Row a H → Column a H) (f : ChoiceFamily a H) : Matrix (Row a H) (Row a H) ℂ :=
  fun r c => PowerSeries.coeff (r.2.1 0 - (f r).2.2)
    ((RationalLogOAI017.rationalPeriodMonomial ((alpha a) ^ r.1.val) r.1.val (omega a)
      ((selection c).1 0) (fun i => (selection c).1 i.succ)).coeff (f r).1.1)

theorem fixedWeights_pos (a : CircularData d ξ A B nu) (i : Fin a.m) :
    0 < fixedWeights a i := MatrixArithmetic.ceil_log_weight_pos (a.q_two_le i)

theorem fixedWeights_lower (a : CircularData d ξ A B nu) (i : Fin a.m) :
    a.wstar ≤ fixedWeights a i := a.wstar_lower i

theorem fixedWeights_one_le (a : CircularData d ξ A B nu) (i : Fin a.m) :
    1 ≤ fixedWeights a i := by
  have hn : 0 < ⌈Real.log (a.q i)⌉₊ := by
    exact_mod_cast MatrixArithmetic.ceil_log_weight_pos (a.q_two_le i)
  change 1 ≤ (⌈Real.log (a.q i)⌉₊ : ℝ)
  exact_mod_cast Nat.succ_le_of_lt hn

theorem rowOrder_le (a : CircularData d ξ A B nu) {H : ℝ} (r : Row a H) :
    (r.2.1 0 : ℝ) ≤ H / (a.v0 : ℝ) := by
  have hr := InterpolationMatrix.row_weight_lt a.v0_pos a.theta_pos (fixedWeights_pos a) r
  have hs : 0 ≤ (∑ i, fixedWeights a i * (r.2.1 i.succ : ℝ)) / (a.theta : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (fixedWeights_pos a i).le (Nat.cast_nonneg _))
      a.theta_pos.le
  apply (le_div_iff₀ a.v0_pos).mpr
  nlinarith

theorem indexWeight_nonneg (a : CircularData d ξ A B nu) {H : ℝ} (t : Transverse a H) :
    0 ≤ indexWeight a t := by
  unfold indexWeight MatrixTranslationBounds.weight
  exact Finset.sum_nonneg fun i _ => mul_nonneg (fixedWeights_pos a i).le (Nat.cast_nonneg _)

theorem indexWeight_le (a : CircularData d ξ A B nu) {H : ℝ} (t : Transverse a H) :
    indexWeight a t ≤ H :=
  (MatrixTranslation.mem_transverseIndices (fixedWeights a) H (fixedWeights_pos a) t.1).mp t.2

/-- Approximation error bound for circular centres `(2 √d i) * (p_i / q_i)` around `(2 √d i) * ξ`. -/
theorem circular_error_exp (a : CircularData d ξ A B nu) (hnu : 0 ≤ nu)
    (j : ℕ) (hj : j ≤ a.K) (i : Fin a.m) :
    ‖(j : ℂ) * (circularCenters a i - omega a)‖ ≤
      Real.exp ((Real.log (2 * Real.sqrt d * (a.K : ℝ)) + nu) - nu * fixedWeights a i) := by
  have hsqrt1 : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast a.d_pos
  have hK1 : (1 : ℝ) ≤ a.K := by exact_mod_cast a.K_pos
  have hjR : (j : ℝ) ≤ a.K := by exact_mod_cast hj
  have h2dK : 0 < 2 * Real.sqrt d * (a.K : ℝ) := by positivity
  have hq1 : 1 ≤ a.q i := (by decide : 1 ≤ 2).trans (a.q_two_le i)
  have hdiff : circularCenters a i - omega a =
      zsqrtdToComplex d (zsqrtdScale d) * ((((a.p i : ℝ) / (a.q i : ℝ) - ξ : ℝ) : ℂ)) := by
    unfold circularCenters omega
    push_cast
    ring
  have hnormScale : ‖zsqrtdToComplex d (zsqrtdScale d)‖ = 2 * Real.sqrt d := by
    rw [zsqrtdToComplex_scale, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg d),
      Complex.norm_I, mul_one]
  have hsmall : ‖(j : ℂ) * (circularCenters a i - omega a)‖ ≤
      2 * Real.sqrt d * (a.K : ℝ) * (a.q i : ℝ) ^ (-nu) := by
    rw [hdiff, norm_mul, norm_mul, Complex.norm_natCast, hnormScale,
      Complex.norm_real, Real.norm_eq_abs]
    have ha : |(a.p i : ℝ) / a.q i - ξ| ≤ (a.q i : ℝ) ^ (-nu) := by
      simpa only [abs_sub_comm] using a.approximations i
    have hmul : (j : ℝ) * (2 * Real.sqrt d) * |(a.p i : ℝ) / a.q i - ξ| ≤
        (a.K : ℝ) * (2 * Real.sqrt d) * (a.q i : ℝ) ^ (-nu) := by
      have h1 : (j : ℝ) * (2 * Real.sqrt d) ≤ (a.K : ℝ) * (2 * Real.sqrt d) :=
        mul_le_mul_of_nonneg_right hjR (by positivity)
      exact mul_le_mul h1 ha (abs_nonneg _) (by positivity)
    linarith [show (j : ℝ) * (2 * Real.sqrt d * |(a.p i : ℝ) / a.q i - ξ|) =
        (j : ℝ) * (2 * Real.sqrt d) * |(a.p i : ℝ) / a.q i - ξ| by ring,
      show (a.K : ℝ) * (2 * Real.sqrt d) * (a.q i : ℝ) ^ (-nu) =
        2 * Real.sqrt d * (a.K : ℝ) * (a.q i : ℝ) ^ (-nu) by ring]
  calc
    ‖(j : ℂ) * (circularCenters a i - omega a)‖
        ≤ 2 * Real.sqrt d * (a.K : ℝ) * (a.q i : ℝ) ^ (-nu) := hsmall
    _ ≤ 2 * Real.sqrt d * (a.K : ℝ) *
          (Real.exp nu * Real.exp (-nu * fixedWeights a i)) :=
        mul_le_mul_of_nonneg_left (rpow_neg_le_exp_ceil_log nu hnu hq1) h2dK.le
    _ = Real.exp ((Real.log (2 * Real.sqrt d * (a.K : ℝ)) + nu) - nu * fixedWeights a i) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log h2dK]
        ring

theorem norm_choiceScalar_le (a : CircularData d ξ A B nu) (hnu : 0 ≤ nu)
    {H : ℝ} (r : Row a H) (t : RowChoice a H r) :
    ‖choiceScalar a r t‖ ≤ Real.exp
      (-nu * (indexWeight a t.1 - rowWeight a r) + H * translationError a) := by
  have hk : ((t.2.2 : ℕ) : ℝ) ≤ H / (a.v0 : ℝ) := by
    apply le_trans _ (rowOrder_le a r)
    exact_mod_cast Nat.le_of_lt_succ t.2.2.isLt
  have hT : ∀ i, 1 ≤ MatrixArithmetic.truncationOrders a.q a.F0 a.v0 i :=
    fun i => MatrixTranslationBounds.truncationOrder_pos a.F0_pos a.v0_pos (fixedWeights_pos a i)
  have hTw : ∀ i, a.F0 * fixedWeights a i ≤
      (a.v0 : ℝ) * MatrixArithmetic.truncationOrders a.q a.F0 a.v0 i :=
    fun _ => MatrixTranslationBounds.truncationOrder_budget a.v0_pos
  have hsqrt1 : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]; exact_mod_cast a.d_pos
  have hK1 : (1 : ℝ) ≤ a.K := by exact_mod_cast a.K_pos
  have hC : 0 ≤ Real.log (2 * Real.sqrt d * (a.K : ℝ)) + nu :=
    add_nonneg (Real.log_nonneg (by nlinarith)) hnu
  have hb := MatrixTranslationBounds.norm_rowScalar_exp_weight_difference
    (fun i => (r.1.val : ℂ) * (circularCenters a i - omega a))
    (MatrixArithmetic.truncationOrders a.q a.F0 a.v0) (beta a r) t.1.1 t.2.1 t.2.2
    (fixedWeights a) (Real.log (2 * Real.sqrt d * (a.K : ℝ)) + nu) nu H a.wstar a.v0 a.F0
    hC hnu a.wstar_pos a.v0_pos a.F0_pos (fixedWeights_lower a) (indexWeight_le a t.1) hk hT hTw
    (fun i => circular_error_exp a hnu r.1.val r.1.isLt.le i)
  simpa only [choiceScalar, indexWeight, rowWeight, translationError, add_assoc] using hb

theorem rowWeight_le_indexWeight_of_ne_zero (a : CircularData d ξ A B nu)
    {H : ℝ} (r : Row a H) (t : RowChoice a H r) (ht : choiceScalar a r t ≠ 0) :
    rowWeight a r ≤ indexWeight a t.1 := by
  have h := RowTranslation.rowScalar_ne_zero_le _ _ _ _ _ _ ht
  unfold rowWeight indexWeight MatrixTranslationBounds.weight
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast h i)
    (fixedWeights_pos a i).le

theorem actualRowCount_pos (a : CircularData d ξ A B nu) {H : ℝ} (hH : 0 < H) :
    0 < actualRowCount a H :=
  MatrixArithmetic.actual_row_card_pos (lt_of_lt_of_le Nat.zero_lt_one a.K_pos)
    a.v0_pos a.theta_pos hH (fixedWeights_pos a)

theorem sum_rowWeight_eq (a : CircularData d ξ A B nu) {H : ℝ} (hH : 0 < H) :
    (∑ r : Row a H, rowWeight a r) = (actualRowCount a H : ℝ) * H * actualMean a H := by
  have hM : (actualRowCount a H : ℝ) ≠ 0 := by exact_mod_cast (actualRowCount_pos a hH).ne'
  unfold actualMean MatrixArithmetic.meanRowWeight
  change (∑ r : Row a H, rowWeight a r) = (actualRowCount a H : ℝ) * H *
    (MatrixArithmetic.rowWeightedSum a.K a.v0 a.theta a.q H / ((actualRowCount a H : ℝ) * H))
  rw [mul_div_cancel₀ _ (mul_ne_zero hM hH.ne')]
  unfold MatrixArithmetic.rowWeightedSum rowWeight MatrixTranslationBounds.weight beta fixedWeights
  simp only [InterpolationMatrix.exponentVector_apply, mul_comm]

theorem low_transverse_capacity (a : CircularData d ξ A B nu) (H : ℝ) :
    (((Finset.univ : Finset (Transverse a H)).filter
      (fun t => indexWeight a t ≤ (a.A_param : ℝ) * H)).card : ℝ) ≤ lowIndexCount a H := by
  classical
  let f : {t : Transverse a H // indexWeight a t ≤ (a.A_param : ℝ) * H} →
      ↥(MatrixTranslation.transverseIndices (fixedWeights a) ((a.A_param : ℝ) * H)) :=
    fun t => ⟨t.1.1, (MatrixTranslation.mem_transverseIndices _ _ (fixedWeights_pos a) _).mpr t.2⟩
  have hinj : Function.Injective f := by
    intro t1 t2 h
    exact Subtype.ext (Subtype.ext (by simpa [f] using congrArg Subtype.val h))
  have hh := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_subtype] at hh
  have hc : Fintype.card ↥(MatrixTranslation.transverseIndices (fixedWeights a)
      ((a.A_param : ℝ) * H)) = lowIndexCount a H := by
    simp only [Fintype.card_coe, MatrixTranslation.card_transverseIndices]
    rfl
  rw [hc] at hh
  exact_mod_cast hh

theorem lowIndexCount_pos (a : CircularData d ξ A B nu) {H : ℝ} (hH : 0 < H) :
    0 < lowIndexCount a H := by
  apply Finset.card_pos.mpr
  refine ⟨fun _ => 0, ?_⟩
  apply (mem_realWeightedSimplex (fixedWeights_pos a)).mpr
  simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero]
  exact mul_nonneg a.A_pos.le hH.le

theorem norm_scalar_product_le (a : CircularData d ξ A B nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (f : ChoiceFamily a H) :
    ‖∏ r, choiceScalar a r (f r)‖ ≤ Real.exp
      (-nu * ((∑ r, indexWeight a (f r).1) - (actualRowCount a H : ℝ) * H * actualMean a H) +
        (actualRowCount a H : ℝ) * H * translationError a) := by
  rw [norm_prod]
  apply (Finset.prod_le_prod₀ (fun r _ => norm_nonneg _) (fun r _ => norm_choiceScalar_le a hnu r (f r))).trans
  rw [← Real.exp_sum]
  apply le_of_eq
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_rowWeight_eq a hH]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, actualRowCount]
  ring_nf

theorem norm_choiceMatrix_le (a : CircularData d ξ A B nu) {H : ℝ} (hH : 0 < H)
    (selection : Row a H → Column a H) (f : ChoiceFamily a H) :
    ‖(choiceMatrix a selection f).det‖ ≤ Real.exp
      (-(Real.log 2 / 4) * (∑ t : Transverse a H,
        (Collision.multiplicity Finset.univ (fun r => (f r).1) t : ℝ) ^ 2) +
        (actualRowCount a H : ℝ) * H *
          (holomorphicError a + Collision.collisionRemainder (actualRowCount a H) H)) := by
  have horders : ((∑ r : Row a H, (r.2.1 0 - ((f r).2.2 : ℕ)) : ℕ) : ℝ) ≤
      (Fintype.card (Row a H) : ℝ) * H / (a.v0 : ℝ) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _r : Row a H, H / (a.v0 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        exact le_trans (by exact_mod_cast Nat.sub_le (r.2.1 0) ((f r).2.2 : ℕ)) (rowOrder_le a r)
      _ = _ := by simp; ring_nf
  let R : NNReal := ⟨a.R0 * a.K, mul_nonneg a.R0_pos.le (Nat.cast_nonneg _)⟩
  have hR1 : 1 ≤ (R : ℝ) := by
    have hK : (1 : ℝ) ≤ a.K := by exact_mod_cast a.K_pos
    have hR0 : 4 ≤ a.R0 := by nlinarith [a.radius_budget, norm_nonneg (omega a)]
    change 1 ≤ a.R0 * a.K
    nlinarith
  have hc := RationalLogOAI017.rational_log_center_radius_budget a.K
    (fun r : Row a H => r.1.val) (omega a) a.R0 a.K_pos (fun r => r.1.isLt) a.radius_budget
  have hexp (j : ℕ) : Complex.exp ((j : ℂ) * omega a) = (alpha a) ^ j := by
    rw [Complex.exp_nat_mul]
    exact congrArg (· ^ j) a.exp_eq
  have hmat : choiceMatrix a selection f =
      fun r c => AnalyticCollision.rowTest (r.2.1 0 - ((f r).2.2 : ℕ))
        (fun t => PeriodAnalytic.columnFunction ((selection c).1 0) (fun i => (selection c).1 i.succ)
          (f r).1.1 ((r.1.val : ℂ) * omega a + Complex.log (1 + t))) := by
    funext r c
    exact RationalLogOAI017.rationalPeriodMonomial_coeff_eq_rowTest _ _ _ _ _ _ _ (hexp r.1.val)
  rw [hmat]
  have hb := RationalLogOAI017.rational_log_monomial_determinant_bound
    (fun r : Row a H => (f r).1) (fun t : Transverse a H => t.1)
    (fun r => r.1.val) (fun r => r.2.1 0 - ((f r).2.2 : ℕ)) (omega a)
    (fun c => (selection c).1 0) (fun c i => (selection c).1 i.succ)
    (fixedWeights a) R hR1 hH a.w0_pos a.wstar_pos (fixedWeights_lower a)
    (fun c => InterpolationMatrix.column_weight_le a.w0_pos (fixedWeights_pos a) (selection c))
    hc horders
  convert! hb using 1

theorem norm_actual_summand_le (a : CircularData d ξ A B nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row a H → Column a H) (f : ChoiceFamily a H) :
    ‖(∏ r, choiceScalar a r (f r)) * (choiceMatrix a selection f).det‖ ≤
    Real.exp ((actualRowCount a H : ℝ) * H *
      (analyticError a + Collision.collisionRemainder (actualRowCount a H) H +
        max (-collisionRate a H)
          (-nu * ((a.A_param : ℝ) * (1 - a.eta) - actualMean a H)))) := by
  classical
  by_cases hs : (∏ r, choiceScalar a r (f r)) = 0
  · simp [hs, Real.exp_nonneg]
  have hmono : (actualRowCount a H : ℝ) * H * actualMean a H ≤ ∑ r, indexWeight a (f r).1 := by
    rw [← sum_rowWeight_eq a hH]
    apply Finset.sum_le_sum
    intro r _
    apply rowWeight_le_indexWeight_of_ne_zero a r (f r)
    exact Finset.prod_ne_zero_iff.mp hs r (Finset.mem_univ r)
  have hb := DeterminantAnalyticBound.translated_summand_bound
    (fun r => (f r).1) (fun t : Transverse a H => indexWeight a t)
    (∏ r, choiceScalar a r (f r)) (choiceMatrix a selection f).det
    hH a.A_pos.le a.eta_pos.le hnu collisionConstant_pos.le
    (by exact_mod_cast lowIndexCount_pos a hH)
    (indexWeight_nonneg a) hmono (low_transverse_capacity a H)
    (norm_scalar_product_le a hnu hH f) (norm_choiceMatrix_le a hH selection f)
  convert! hb using 1
  congr 1
  unfold analyticError collisionRate collisionConstant actualRowCount
  ring_nf

theorem circular_minor_expansion (a : CircularData d ξ A B nu) {H : ℝ}
    (selection : Row a H → Column a H) :
    (circularSelectedMinor d a.K a.w0 a.v0 a.theta a.F0 H A B a.p a.q selection).det =
      ∑ f : ChoiceFamily a H, (∏ r, choiceScalar a r (f r)) * (choiceMatrix a selection f).det := by
  classical
  have hp : ∀ r c : Row a H,
      (RationalLogOAI017.rationalPeriodMonomial ((alpha a) ^ r.1.val) r.1.val (omega a)
        ((selection c).1 0) (fun i => (selection c).1 i.succ)).support ⊆
        MatrixTranslation.transverseIndices (fixedWeights a) H := by
    intro r c
    apply IrrationalityReview.OAIFormalLogAdapter.centeredPeriodMonomial_support_subset _ _ _ _ _ _ _
      (fixedWeights_pos a)
    have hc := InterpolationMatrix.column_weight_le a.w0_pos (fixedWeights_pos a) (selection c)
    have hz : 0 ≤ (a.w0 : ℝ) * ((selection c).1 0 : ℝ) :=
      mul_nonneg a.w0_pos.le (Nat.cast_nonneg _)
    linarith
  have hmat : circularSelectedMinor d a.K a.w0 a.v0 a.theta a.F0 H A B a.p a.q selection =
      fun r c => ((alpha a) ^ r.1.val) ^ ((selection c).1 0) *
        InterpolationMatrix.entry (circularCenters a)
          (fun k => InterpolationMatrix.truncatedLog (MatrixArithmetic.truncationOrders a.q a.F0 a.v0 k))
          r.1.val (r.2.1 0) (fun i => r.2.1 i.succ) ((selection c).1 0) (fun i => (selection c).1 i.succ) := by
    funext r c
    exact IrrationalityReview.OAIFormalLogAdapter.centeredEntry_eq_original_entry _ _ _ _ _ _ _ _
  rw [hmat]
  exact RationalLogOAI017.rational_det_matrix_translation
    (fun r : Row a H => (alpha a) ^ r.1.val) (circularCenters a)
    (MatrixArithmetic.truncationOrders a.q a.F0 a.v0)
    (fun r : Row a H => r.1.val) (fun r => r.2.1 0) (omega a)
    (fun r i => r.2.1 i.succ) (fun c => (selection c).1 0)
    (fun c i => (selection c).1 i.succ) (MatrixTranslation.transverseIndices (fixedWeights a) H) hp

theorem card_choiceFamily_le (a : CircularData d ξ A B nu) (H : ℝ) :
    Fintype.card (ChoiceFamily a H) ≤
      RationalLogReview.Analytic.translationTermCount a.m a.v0 H ^ actualRowCount a H := by
  classical
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _r : Row a H, RationalLogReview.Analytic.translationTermCount a.m a.v0 H := by
      apply Finset.prod_le_prod
      intro r _
      exact MatrixTranslation.row_term_count (fixedWeights a) H a.v0
        (fixedWeights_one_le a) (beta a r) (r.2.1 0) (rowOrder_le a r)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, actualRowCount]

noncomputable def analyticRemainder (a : CircularData d ξ A B nu) (H : ℝ) : ℝ :=
  Collision.collisionRemainder (actualRowCount a H) H +
    Real.log (RationalLogReview.Analytic.translationTermCount a.m a.v0 H : ℝ) / H

/-- **Analytic upper bound for `circularSelectedMinor`.** -/
theorem circular_minor_analytic_bound (a : CircularData d ξ A B nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row a H → Column a H)
    (hne : (circularSelectedMinor d a.K a.w0 a.v0 a.theta a.F0 H A B a.p a.q selection).det ≠ 0) :
    Real.log ‖(circularSelectedMinor d a.K a.w0 a.v0 a.theta a.F0 H A B a.p a.q selection).det‖ /
        ((actualRowCount a H : ℝ) * H) ≤
      analyticError a + analyticRemainder a H +
        max (-collisionRate a H)
          (-nu * ((a.A_param : ℝ) * (1 - a.eta) - actualMean a H)) := by
  have hQ : (0 : ℝ) < RationalLogReview.Analytic.translationTermCount a.m a.v0 H := by
    unfold RationalLogReview.Analytic.translationTermCount
    positivity
  have hc : (Fintype.card (ChoiceFamily a H) : ℝ) ≤
      (RationalLogReview.Analytic.translationTermCount a.m a.v0 H : ℝ) ^ actualRowCount a H := by
    exact_mod_cast card_choiceFamily_le a H
  have hb := DeterminantAnalyticBound.log_norm_sum_le
    (fun f : ChoiceFamily a H => (∏ r, choiceScalar a r (f r)) * (choiceMatrix a selection f).det)
    (circularSelectedMinor d a.K a.w0 a.v0 a.theta a.F0 H A B a.p a.q selection).det
    (actualRowCount_pos a hH) hH hQ hc
    (circular_minor_expansion a selection) hne (norm_actual_summand_le a hnu hH selection)
  convert! hb using 1
  unfold analyticRemainder
  ring

theorem tendsto_analyticRemainder (a : CircularData d ξ A B nu) :
    Tendsto (analyticRemainder a) atTop (𝓝 0) := by
  have hv : 0 < a.v0 := by exact_mod_cast a.v0_pos
  have ht : 0 < a.theta := by exact_mod_cast a.theta_pos
  have hcount := MatrixCounting.tendsto_rowCount_normalized a.K a.v0 a.theta a.q hv ht a.q_two_le
  have hlead : 0 < (a.K : ℝ) * (a.theta : ℝ) ^ a.m /
      (((a.m + 1).factorial : ℝ) * (a.v0 : ℝ) * ∏ i, MatrixArithmetic.logWeights a.q i) := by
    apply div_pos
    · exact mul_pos (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one a.K_pos) (pow_pos a.theta_pos _)
    · exact mul_pos (mul_pos (by positivity) a.v0_pos)
        (Finset.prod_pos fun i _ => fixedWeights_pos a i)
  have hr := RationalLogReview.Analytic.tendsto_collisionRemainder_of_normalized_pow
    (M := actualRowCount a) hcount hlead
  have hq := RationalLogReview.Analytic.tendsto_log_translationTermCount_div a.m a.v0_pos
  convert! hr.add hq using 1
  norm_num

theorem actualMean_bounds (a : CircularData d ξ A B nu) (H : ℝ) (hH : 0 < H) :
    0 ≤ actualMean a H ∧ actualMean a H ≤ (a.theta : ℝ) :=
  ⟨MatrixArithmetic.meanRowWeight_nonneg _ _ _ _ hH.le,
    MatrixArithmetic.meanRowWeight_le_theta a.q a.q_two_le
      (Nat.zero_lt_of_lt a.K_pos) a.v0_pos a.theta_pos hH⟩

theorem tendsto_collisionRate (a : CircularData d ξ A B nu) :
    Tendsto (collisionRate a) atTop (𝓝 (collisionLimit a)) := by
  have hv : 0 < a.v0 := by exact_mod_cast a.v0_pos
  have ht : 0 < a.theta := by exact_mod_cast a.theta_pos
  have hA : 0 < a.A_param := by exact_mod_cast a.A_pos
  have hh := MatrixCounting.tendsto_collisionRatio a.K a.v0 a.theta a.A_param a.q
    hv ht hA a.q_two_le collisionConstant a.eta
  have he : collisionConstant * a.eta ^ 2 * (a.K : ℝ) * (a.theta : ℝ) ^ a.m /
      (((a.m : ℝ) + 1) * (a.v0 : ℝ) * (a.A_param : ℝ) ^ a.m) = collisionLimit a := by
    unfold collisionLimit
    ring
  rw [he] at hh
  exact hh

end FixedData

end ArctanPartlySmooth.Analytic
