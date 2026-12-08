-- Adapted from MuBLog/Param/Main.lean (Apache-2.0) for moving-centre circular logarithms
-- over `ℤ[√(-d)]` (`d ≥ 1`).
import ArctanPartlySmooth.Determinant
import ArctanPartlySmooth.Analytic
import ArctanPartlySmooth.Data
import ArctanPartlySmooth.Statements
import RationalLogMain

/-!
# Moving-centre fixed-base partly smooth theorem over `ℤ[√(-d)]`

For any integer `d ≥ 1`, any real `ξ`, and any nonzero `A, B ∈ ℤ[√(-d)]` such that
`Complex.exp ((2 √d i) * ξ) = φ A / φ B` is NOT a root of unity, proves
`FixedBaseLowerBound ξ b` for every integer base `b ≥ 2`.
-/

set_option autoImplicit false

namespace ArctanPartlySmooth

open Filter OAI.PiExponent
open scoped Topology

/-! ## Cheap-label cap from collision rate -/

private theorem cheap_count_of_collision {K M N : ℕ} {w H c η : ℝ}
    (hw : 0 < w) (hH : w ≤ H) (hK : 2 * K ≤ w)
    (hc1 : c ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hrate : 1 ≤ c * η ^ 2 * (M : ℝ) / (H * N)) :
    ((K * (⌊H / w⌋₊ + 1) * N : ℕ) : ℝ) ≤ η * M := by
  have hp : 0 < H := hw.trans_le hH
  have hN : N ≠ 0 := by
    intro hz
    simp [hz] at hrate
    linarith
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hfloor : (⌊H / w⌋₊ : ℝ) ≤ H / w := Nat.floor_le (div_nonneg hp.le hw.le)
  have h1 : 1 ≤ H / w := (le_div_iff₀ hw).mpr (by linarith)
  have h2 : (⌊H / w⌋₊ : ℝ) + 1 ≤ 2 * (H / w) := by linarith
  have h3 : (K : ℝ) * ((⌊H / w⌋₊ : ℝ) + 1) ≤ H := calc
    _ ≤ K * (2 * (H / w)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((2 * K : ℝ) / w) * H := by ring
    _ ≤ 1 * H := mul_le_mul_of_nonneg_right ((div_le_one hw).mpr hK) hp.le
    _ = H := one_mul _
  have hsum := (le_div_iff₀ (mul_pos hp hn)).mp hrate
  have hsquare : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  have hcη : c * η ^ 2 ≤ η := (mul_le_of_le_one_left (sq_nonneg _) hc1).trans hsquare
  push_cast
  exact (mul_le_mul_of_nonneg_right h3 hn.le).trans
    ((by linarith : H * (N : ℝ) ≤ c * η ^ 2 * (M : ℝ)).trans
      (mul_le_mul_of_nonneg_right hcη (Nat.cast_nonneg _)))

/-! ## Radius, height, and analytic data assembly -/

noncomputable def circularRadius (d : ℕ) (ξ : ℝ) : ℝ :=
  4 * (‖zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ)‖ + 1)

theorem four_le_circularRadius (d : ℕ) (ξ : ℝ) : 4 ≤ circularRadius d ξ := by
  unfold circularRadius
  nlinarith [norm_nonneg (zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ))]

noncomputable def scaledCircularRadius (d : ℕ) (ξ : ℝ) : ℝ :=
  circularRadius d ξ * Real.sqrt d

theorem one_le_scaledCircularRadius {d : ℕ} (hd : 1 ≤ d) (ξ : ℝ) :
    1 ≤ scaledCircularRadius d ξ := by
  unfold scaledCircularRadius
  have h1 : 4 ≤ circularRadius d ξ := four_le_circularRadius d ξ
  have h2 : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact_mod_cast hd
  nlinarith

noncomputable def circularHeight (d : ℕ) (B : Zsqrtd (-(d : ℤ))) : ℝ :=
  Real.log ‖zsqrtdToComplex d B‖

theorem circularHeight_nonneg {d : ℕ} (hd : 1 ≤ d) {B : Zsqrtd (-(d : ℤ))} (hB : B ≠ 0) :
    0 ≤ circularHeight d B :=
  Real.log_nonneg (one_le_norm_zsqrtdToComplex hd hB)

section Assembly

variable {d : ℕ} {ξ : ℝ} {A B : Zsqrtd (-(d : ℤ))} {b : ℕ} {nu U Lambda c : ℝ}

/-- Build `Analytic.CircularData` at exponent `ν` from `PartlySmoothData` at `ν + U`. -/
noncomputable def PartlySmoothData.toCircularAnalytic (hd : 1 ≤ d) (hB : B ≠ 0)
    (hexp : Complex.exp (zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ)) =
      zsqrtdToComplex d A / zsqrtdToComplex d B)
    (dat : PartlySmoothData ξ b nu U Lambda c (scaledCircularRadius d ξ) (circularHeight d B)) :
    Analytic.CircularData d ξ A B nu := {
  d_pos := hd, B_ne := hB, exp_eq := hexp,
  m := dat.sel.m, K := dat.sel.K, K_pos := dat.sel.K_pos,
  w0 := dat.sel.w0, v0 := dat.sel.v0, theta := dat.sel.base.theta, A_param := dat.sel.base.A,
  w0_pos := dat.sel.w0_pos, v0_pos := dat.sel.v0_pos, theta_pos := dat.sel.base.theta_pos,
  A_pos := dat.sel.base.A_pos, eta := dat.sel.base.eta, eta_pos := dat.sel.base.eta_pos,
  F0 := dat.sel.F0, F0_pos := dat.sel.F0_pos, wstar := dat.sel.wstar, wstar_pos := dat.sel.wstar_pos,
  R0 := circularRadius d ξ,
  R0_pos := lt_of_lt_of_le (by norm_num) (four_le_circularRadius d ξ),
  p := fun i => dat.p i.val, q := fun i => dat.sel.q i.val,
  q_two_le := fun i => (dat.sel.approximations i.val).1,
  approximations := fun i => dat.approximations i.val,
  wstar_lower := by
    intro i
    change dat.sel.wstar ≤ (⌈Real.log (dat.sel.q i.val)⌉₊ : ℝ)
    rw [← dat.sel.w_log i.val]
    exact dat.sel.wstar_lower i,
  radius_budget := le_rfl
}

noncomputable def sourceWeightsOf (a : Analytic.CircularData d ξ A B nu) : Fin (a.m + 1) → ℚ :=
  Fin.cases a.w0 (fun i => (⌈Real.log (a.q i)⌉₊ : ℚ))

noncomputable def targetWeightsOf (a : Analytic.CircularData d ξ A B nu) : Fin (a.m + 1) → ℚ :=
  Fin.cases a.v0 (fun i => (⌈Real.log (a.q i)⌉₊ : ℚ) / a.theta)

theorem sourceWeightsOf_eq (hd : 1 ≤ d) (hB : B ≠ 0)
    (hexp : Complex.exp (zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ)) =
      zsqrtdToComplex d A / zsqrtdToComplex d B)
    (dat : PartlySmoothData ξ b nu U Lambda c (scaledCircularRadius d ξ) (circularHeight d B)) :
    sourceWeightsOf (dat.toCircularAnalytic hd hB hexp) =
      RationalLogReview.GeometryParameters.sourceWeights dat.sel := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem targetWeightsOf_eq (hd : 1 ≤ d) (hB : B ≠ 0)
    (hexp : Complex.exp (zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ)) =
      zsqrtdToComplex d A / zsqrtdToComplex d B)
    (dat : PartlySmoothData ξ b nu U Lambda c (scaledCircularRadius d ξ) (circularHeight d B)) :
    targetWeightsOf (dat.toCircularAnalytic hd hB hexp) =
      RationalLogReview.GeometryParameters.targetWeights dat.sel := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem sourceWeightsOf_cast (a : Analytic.CircularData d ξ A B nu) (i : Fin (a.m + 1)) :
    (sourceWeightsOf a i : ℝ) =
      InterpolationMatrix.columnWeights (a.w0 : ℝ) (MatrixArithmetic.logWeights a.q) i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    simp [sourceWeightsOf, InterpolationMatrix.columnWeights, MatrixArithmetic.logWeights]

theorem targetWeightsOf_cast (a : Analytic.CircularData d ξ A B nu) (i : Fin (a.m + 1)) :
    (targetWeightsOf a i : ℝ) =
      InterpolationMatrix.rowWeights (a.v0 : ℝ) (a.theta : ℝ) (MatrixArithmetic.logWeights a.q) i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    simp [targetWeightsOf, InterpolationMatrix.rowWeights, MatrixArithmetic.logWeights]

theorem targetWeightsOf_pos (a : Analytic.CircularData d ξ A B nu) (i : Fin (a.m + 1)) :
    0 < targetWeightsOf a i := by
  cases i using Fin.cases with
  | zero => exact_mod_cast a.v0_pos
  | succ j =>
    have hpos : (0 : ℝ) < (⌈Real.log (a.q j)⌉₊ : ℝ) := MatrixArithmetic.ceil_log_weight_pos (a.q_two_le j)
    have hq : (0 : ℚ) < (⌈Real.log (a.q j)⌉₊ : ℚ) := by exact_mod_cast hpos
    exact div_pos hq (by exact_mod_cast a.theta_pos)

/-- Cofinal distinct-centre interpolation at multiplicative centres `α ^ j` and
additive centres `(2 √(-d)) * j * p_i / q_i`. -/
theorem cofinal_circular_packets (hd : 1 ≤ d) (hA : A ≠ 0) (hB : B ≠ 0)
    (hexp : Complex.exp (zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ)) =
      zsqrtdToComplex d A / zsqrtdToComplex d B)
    (hrou : ∀ N : ℕ, 0 < N → (zsqrtdToComplex d A / zsqrtdToComplex d B) ^ N ≠ 1)
    (dat : PartlySmoothData ξ b nu U Lambda c (scaledCircularRadius d ξ) (circularHeight d B))
    (L : ℝ) :
    ∃ H : ℚ, L ≤ (H : ℝ) ∧
      Function.Surjective (DistinctMultiplicative.packetMapAt
        (sourceWeightsOf (dat.toCircularAnalytic hd hB hexp))
        (targetWeightsOf (dat.toCircularAnalytic hd hB hexp)) H
        (fun j : Fin dat.sel.K => (zsqrtdToComplex d A / zsqrtdToComplex d B) ^ j.val)
        (fun j : Fin dat.sel.K => fun i =>
          (j.val : ℂ) * (zsqrtdToComplex d (zsqrtdScale d) * (dat.p i.val : ℂ) / (dat.sel.q i.val : ℂ)))) := by
  have hA_interp := DistinctMultiplicative.Degree.Weighted.eventual_interpolation_of_separated_weights
    (RationalLogReview.GeometryParameters.sourceWeights dat.sel) (RationalLogReview.GeometryParameters.targetWeights dat.sel)
    (RationalLogReview.GeometryParameters.sourceWeights_pos dat.sel) (RationalLogReview.GeometryParameters.targetWeights_pos dat.sel)
    dat.sel.K dat.sel.sigma (by exact_mod_cast dat.sel.sigma_pos)
    (RationalLogReview.GeometryParameters.curve_volume dat.sel)
    (RationalLogReview.GeometryParameters.curve_separated_weight_products dat.sel)
    (RationalLogReview.GeometryParameters.curve_coordinate_ratio dat.sel)
  obtain ⟨R, hR, _hW, _hV, hpacket⟩ := hA_interp
  have hAne : zsqrtdToComplex d A ≠ 0 := by rwa [ne_eq, zsqrtdToComplex_eq_zero_iff hd]
  have hBne : zsqrtdToComplex d B ≠ 0 := by rwa [ne_eq, zsqrtdToComplex_eq_zero_iff hd]
  have hαne : zsqrtdToComplex d A / zsqrtdToComplex d B ≠ 0 := div_ne_zero hAne hBne
  have hy0 : ∀ j : Fin dat.sel.K, (zsqrtdToComplex d A / zsqrtdToComplex d B) ^ j.val ≠ 0 :=
    fun j => pow_ne_zero j.val hαne
  have hyinj : Function.Injective (fun j : Fin dat.sel.K =>
      (zsqrtdToComplex d A / zsqrtdToComplex d B) ^ j.val) := by
    intro i j hij
    exact Fin.ext (pow_injective_of_not_root_of_unity hαne hrou hij)
  have hsurj := hpacket
    (fun j : Fin dat.sel.K => (zsqrtdToComplex d A / zsqrtdToComplex d B) ^ j.val)
    (fun j : Fin dat.sel.K => fun i =>
      (j.val : ℂ) * (zsqrtdToComplex d (zsqrtdScale d) * (dat.p i.val : ℂ) / (dat.sel.q i.val : ℂ)))
    hy0 hyinj
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (R : ℝ)) atTop atTop :=
    Tendsto.atTop_mul_const (by exact_mod_cast hR) tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hlarge⟩ := (hsurj.and (hlim.eventually (eventually_ge_atTop L))).exists
  refine ⟨(n : ℚ) * (R : ℚ), by simpa using hlarge, ?_⟩
  rw [sourceWeightsOf_eq, targetWeightsOf_eq]
  exact hn

/-- The arithmetic error of `normalized_lower_circular` at `CircularData`. -/
noncomputable def arithErrorOf (U : ℝ) (a : Analytic.CircularData d ξ A B nu) : ℝ :=
  Arithmetic.lcmConstant * a.F0 * a.m / a.v0 +
    Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights a.q i +
    ((a.theta : ℝ) + U) / a.wstar +
    ((a.K - 1 : ℕ) : ℝ) * Real.log ‖zsqrtdToComplex d B‖ / a.w0

/-- The sum of arithmetic and analytic errors fits strictly inside `dat.sel.epsilon`,
using `log (2 √d K) + log (2 R0 K) = log (2 K) + log (2 (R0 √d) K)` and `(θ + U) + ν = θ + (ν + U)`. -/
theorem error_sum_lt_epsilon (hd : 1 ≤ d) (hB : B ≠ 0) (hU : 0 ≤ U)
    (hexp : Complex.exp (zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ)) =
      zsqrtdToComplex d A / zsqrtdToComplex d B)
    (dat : PartlySmoothData ξ b nu U Arithmetic.lcmConstant c
      (scaledCircularRadius d ξ) (circularHeight d B)) :
    arithErrorOf U (dat.toCircularAnalytic hd hB hexp) +
      Analytic.analyticError (dat.toCircularAnalytic hd hB hexp) < dat.sel.epsilon := by
  have hK : ((dat.sel.K - 1 : ℕ) : ℝ) = (dat.sel.K : ℝ) - 1 := by
    rw [Nat.cast_sub dat.sel.K_pos, Nat.cast_one]
  have hsum : (∑ i, 1 / MatrixArithmetic.logWeights (dat.toCircularAnalytic hd hB hexp).q i) =
      ∑ i : Fin dat.sel.m, 1 / dat.sel.w (i.val + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dat.sel.w_log i.val]
    rfl
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact_mod_cast hd
  have hKpos : (0 : ℝ) < dat.sel.K := by exact_mod_cast dat.sel.K_pos
  have hR0pos : 0 < circularRadius d ξ := lt_of_lt_of_le (by norm_num) (four_le_circularRadius d ξ)
  have hlog_shift :
      Real.log (2 * Real.sqrt d * (dat.sel.K : ℝ)) +
        Real.log (2 * (circularRadius d ξ * (dat.sel.K : ℝ))) =
      Real.log (2 * (dat.sel.K : ℝ)) +
        Real.log (2 * scaledCircularRadius d ξ * (dat.sel.K : ℝ)) := by
    have h1 : 2 * Real.sqrt d * (dat.sel.K : ℝ) = (2 * (dat.sel.K : ℝ)) * Real.sqrt d := by ring
    have h2 : 2 * scaledCircularRadius d ξ * (dat.sel.K : ℝ) =
        (2 * (circularRadius d ξ * (dat.sel.K : ℝ))) * Real.sqrt d := by
      unfold scaledCircularRadius; ring
    rw [h1, h2, Real.log_mul (by positivity) hsqrt_pos.ne',
      Real.log_mul (by positivity) hsqrt_pos.ne']
    ring
  have hrad_le : circularRadius d ξ * (dat.sel.K : ℝ) / (dat.sel.w0 : ℝ) ≤
      scaledCircularRadius d ξ * (dat.sel.K : ℝ) / (dat.sel.w0 : ℝ) := by
    apply div_le_div_of_nonneg_right _ dat.sel.w0_pos.le
    unfold scaledCircularRadius
    nlinarith [mul_pos hR0pos hKpos]
  have hnuF : nu / dat.sel.F0 ≤ (nu + U) / dat.sel.F0 :=
    div_le_div_of_nonneg_right (by linarith) dat.sel.F0_pos.le
  have h1 := dat.sel.initial_margin
  have h2 := dat.sel.dimension_margin
  have h3 := dat.sel.weight_margin
  have heq : arithErrorOf U (dat.toCircularAnalytic hd hB hexp) +
      Analytic.analyticError (dat.toCircularAnalytic hd hB hexp) =
      nu / dat.sel.F0 +
      ((Arithmetic.lcmConstant * dat.sel.F0 * (dat.sel.m : ℝ) + 2 * Real.log 2) / (dat.sel.v0 : ℝ) +
        (circularRadius d ξ * (dat.sel.K : ℝ) +
          ((dat.sel.K : ℝ) - 1) * circularHeight d B) / (dat.sel.w0 : ℝ)) +
      (Arithmetic.lcmConstant * (∑ i : Fin dat.sel.m, 1 / dat.sel.w (i.val + 1)) +
        RationalLogReview.Parameters.weightErrorCoefficient (nu + U) dat.sel.base.theta
          (scaledCircularRadius d ξ) dat.sel.K / dat.sel.wstar) := by
    unfold arithErrorOf Analytic.analyticError Analytic.translationError
      Analytic.holomorphicError circularHeight RationalLogReview.Parameters.weightErrorCoefficient
    rw [hsum]
    dsimp only [PartlySmoothData.toCircularAnalytic]
    rw [hK]
    have hsplit : (Real.log 4 + Real.log (2 * Real.sqrt d * (dat.sel.K : ℝ)) + nu) / dat.sel.wstar +
        Real.log (2 * (circularRadius d ξ * (dat.sel.K : ℝ))) / dat.sel.wstar =
        (Real.log 4 + Real.log (2 * (dat.sel.K : ℝ)) + nu +
          Real.log (2 * scaledCircularRadius d ξ * (dat.sel.K : ℝ))) / dat.sel.wstar := by
      rw [← add_div]
      congr 1
      linarith [hlog_shift]
    linarith [hsplit, show ((dat.sel.base.theta : ℝ) + U) / dat.sel.wstar +
        (Real.log 4 + Real.log (2 * (dat.sel.K : ℝ)) + nu +
          Real.log (2 * scaledCircularRadius d ξ * (dat.sel.K : ℝ))) / dat.sel.wstar =
        ((dat.sel.base.theta : ℝ) + Real.log 4 + Real.log (2 * (dat.sel.K : ℝ)) + (nu + U) +
          Real.log (2 * scaledCircularRadius d ξ * (dat.sel.K : ℝ))) / dat.sel.wstar by ring,
      show Arithmetic.lcmConstant * dat.sel.F0 * (dat.sel.m : ℝ) / (dat.sel.v0 : ℝ) +
          Real.log 2 / (dat.sel.v0 : ℝ) + Real.log 2 / (dat.sel.v0 : ℝ) =
        (Arithmetic.lcmConstant * dat.sel.F0 * (dat.sel.m : ℝ) + 2 * Real.log 2) / (dat.sel.v0 : ℝ) by ring,
      show ((dat.sel.K : ℝ) - 1) * Real.log ‖zsqrtdToComplex d B‖ / (dat.sel.w0 : ℝ) +
          circularRadius d ξ * (dat.sel.K : ℝ) / (dat.sel.w0 : ℝ) =
        (circularRadius d ξ * (dat.sel.K : ℝ) + ((dat.sel.K : ℝ) - 1) * Real.log ‖zsqrtdToComplex d B‖) /
          (dat.sel.w0 : ℝ) by ring]
  have hdim_le :
      (circularRadius d ξ * (dat.sel.K : ℝ) + ((dat.sel.K : ℝ) - 1) * circularHeight d B) /
        (dat.sel.w0 : ℝ) ≤
      (scaledCircularRadius d ξ * (dat.sel.K : ℝ) + ((dat.sel.K : ℝ) - 1) * circularHeight d B) /
        (dat.sel.w0 : ℝ) := by
    rw [add_div, add_div]
    linarith [hrad_le]
  rw [heq]
  linarith

theorem two_K_le_w0 (hd : 1 ≤ d) (hB : B ≠ 0) (hLambda : 0 < Lambda)
    (dat : PartlySmoothData ξ b nu U Lambda c (scaledCircularRadius d ξ) (circularHeight d B)) :
    (2 : ℝ) * dat.sel.K ≤ dat.sel.w0 := by
  have h2 := dat.sel.dimension_margin
  have he := dat.sel.epsilon_le_half
  have hw := dat.sel.w0_pos
  have hv := dat.sel.v0_pos
  have hR0 : 1 ≤ scaledCircularRadius d ξ := one_le_scaledCircularRadius hd ξ
  have hD : 0 ≤ circularHeight d B := circularHeight_nonneg hd hB
  have hK1 : (1 : ℝ) ≤ dat.sel.K := by exact_mod_cast dat.sel.K_pos
  have hfirst : 0 ≤ (Lambda * dat.sel.F0 * (dat.sel.m : ℝ) + 2 * Real.log 2) / (dat.sel.v0 : ℝ) := by
    apply div_nonneg _ hv.le
    have := dat.sel.F0_pos
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hsecond : (scaledCircularRadius d ξ * (dat.sel.K : ℝ) +
      ((dat.sel.K : ℝ) - 1) * circularHeight d B) / (dat.sel.w0 : ℝ) < 1 / 6 := by
    linarith
  rw [div_lt_iff₀ hw] at hsecond
  have : (0 : ℝ) ≤ ((dat.sel.K : ℝ) - 1) * circularHeight d B := mul_nonneg (by linarith) hD
  nlinarith

/-- Contradiction from `PartlySmoothData` for any moving-centre circular logarithm over `ℤ[√(-d)]`. -/
theorem no_circular_partlySmoothData (hd : 1 ≤ d) (hA : A ≠ 0) (hB : B ≠ 0) (hb : 2 ≤ b)
    (hexp : Complex.exp (zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ)) =
      zsqrtdToComplex d A / zsqrtdToComplex d B)
    (hrou : ∀ N : ℕ, 0 < N → (zsqrtdToComplex d A / zsqrtdToComplex d B) ^ N ≠ 1)
    (hU0 : 0 ≤ U) (hU1 : U ≤ 1) (hnuU : 2 < nu + U)
    (dat : PartlySmoothData ξ b nu U Arithmetic.lcmConstant Analytic.collisionConstant
      (scaledCircularRadius d ξ) (circularHeight d B)) : False := by
  classical
  let a := dat.toCircularAnalytic hd hB hexp
  have hnu1 : 1 ≤ nu := by linarith
  have hx : 0 ≤ (a.A_param : ℝ) * (1 - a.eta) :=
    (mul_pos dat.sel.base.A_pos (sub_pos.mpr dat.sel.base.eta_lt_one)).le
  have hEε : arithErrorOf U a + Analytic.analyticError a < dat.sel.epsilon :=
    error_sum_lt_epsilon hd hB hU0 hexp dat
  have hgap : arithErrorOf U a + Analytic.analyticError a <
      (nu + U) * ((a.A_param : ℝ) * (1 - a.eta) - a.theta) - (1 - a.theta) :=
    hEε.trans dat.sel.epsilon_lt_gap
  have hE : arithErrorOf U a + Analytic.analyticError a < 1 / 2 :=
    lt_of_lt_of_le hEε dat.sel.epsilon_le_half
  have hlim2 : 2 < Analytic.collisionLimit a := dat.sel.collision_margin
  have hsum : Tendsto (fun H : ℝ => arithErrorOf U a + Analytic.analyticError a +
      Analytic.analyticRemainder a H) atTop
      (𝓝 (arithErrorOf U a + Analytic.analyticError a + 0)) :=
    tendsto_const_nhds.add (Analytic.tendsto_analyticRemainder a)
  have hsmall : ∀ᶠ H : ℝ in atTop,
      arithErrorOf U a + Analytic.analyticError a + Analytic.analyticRemainder a H <
        (nu + U) * ((a.A_param : ℝ) * (1 - a.eta) - a.theta) - (1 - a.theta) :=
    hsum.eventually (Iio_mem_nhds (by simpa using hgap))
  have hdiff : Tendsto (fun H : ℝ => Analytic.collisionRate a H -
      (1 + (arithErrorOf U a + Analytic.analyticError a) + Analytic.analyticRemainder a H)) atTop
      (𝓝 (Analytic.collisionLimit a - (1 + (arithErrorOf U a + Analytic.analyticError a) + 0))) :=
    (Analytic.tendsto_collisionRate a).sub (tendsto_const_nhds.add
      (Analytic.tendsto_analyticRemainder a))
  have hlarge : ∀ᶠ H : ℝ in atTop, 0 < Analytic.collisionRate a H -
      (1 + (arithErrorOf U a + Analytic.analyticError a) + Analytic.analyticRemainder a H) :=
    hdiff.eventually (Ioi_mem_nhds (by linarith))
  have hrate : ∀ᶠ H : ℝ in atTop, 1 < Analytic.collisionRate a H :=
    (Analytic.tendsto_collisionRate a).eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hsmall.and (hlarge.and hrate))
  obtain ⟨H, hLH, hpacket⟩ := cofinal_circular_packets hd hA hB hexp hrou dat
    (max L (max 1 (dat.sel.w0 : ℝ)))
  have hHL : L ≤ (H : ℝ) := (le_max_left _ _).trans hLH
  have hH1 : (1 : ℝ) ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hLH
  have hHw : (dat.sel.w0 : ℝ) ≤ H := ((le_max_right _ _).trans (le_max_right _ _)).trans hLH
  have hHr : (0 : ℝ) < H := lt_of_lt_of_le zero_lt_one hH1
  obtain ⟨hsm, hlg, hrt⟩ := hL H hHL
  -- nonzero circular minor at degree H via vendored generic matrix bridge
  have hFtheta : 1 ≤ a.F0 * (a.theta : ℝ) := by
    change 1 ≤ dat.sel.F0 * (dat.sel.base.theta : ℝ)
    have hf := (div_lt_iff₀ dat.sel.base.theta_pos).mp dat.sel.F0_large
    linarith
  have hT := IrrationalityReview.RationalLogMatrixBridge.truncationOrders_satisfy_packet_weight
    a.q a.q_two_le a.F0 a.v0 a.theta a.v0_pos a.theta_pos hFtheta
    (targetWeightsOf a) (targetWeightsOf_cast a)
  obtain ⟨selection, _hinj, hdet⟩ :=
    IrrationalityReview.RationalLogMatrixBridge.nonzero_centered_minor_of_actual_packet_surjective
      a.K a.w0 a.v0 a.theta (MatrixArithmetic.logWeights a.q) H a.w0_pos
      (fun i => MatrixArithmetic.ceil_log_weight_pos (a.q_two_le i))
      (sourceWeightsOf a) (targetWeightsOf a) (targetWeightsOf_pos a)
      (sourceWeightsOf_cast a) (targetWeightsOf_cast a)
      (fun j : Fin a.K => (zsqrtdToComplex d A / zsqrtdToComplex d B) ^ j.val)
      (fun i => zsqrtdToComplex d (zsqrtdScale d) * (a.p i : ℂ) / (a.q i : ℂ))
      (MatrixArithmetic.truncationOrders a.q a.F0 a.v0) hT hpacket
  have hdet' : (circularSelectedMinor d a.K a.w0 a.v0 a.theta a.F0 (H : ℝ) A B a.p a.q selection).det ≠ 0 :=
    hdet
  -- analytic upper bound at exponent ν
  have hu := Analytic.circular_minor_analytic_bound a (by linarith) hHr selection hdet'
  have hmean := Analytic.actualMean_bounds a (H : ℝ) hHr
  -- arithmetic lower bound via normalized_lower_circular
  have hc1 : Analytic.collisionConstant ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    unfold Analytic.collisionConstant
    linarith
  have h2K : (2 : ℝ) * a.K ≤ a.w0 := two_K_le_w0 hd hB Arithmetic.lcmConstant_pos dat
  have hcount := cheap_count_of_collision (K := a.K)
    (M := Analytic.actualRowCount a H) (N := Analytic.lowIndexCount a H) a.w0_pos hHw h2K hc1
    a.eta_pos.le dat.sel.base.eta_lt_one.le hrt.le
  let f (i : Fin a.m) : ℕ := (dat.q_power i.val).choose
  let n (i : Fin a.m) : ℕ := (dat.q_power i.val).choose_spec.choose
  have hqn (i : Fin a.m) : a.q i = f i * b ^ n i := (dat.q_power i.val).choose_spec.choose_spec.1
  have hshare (i : Fin a.m) : U * Real.log (a.q i) ≤ (n i : ℝ) * Real.log b :=
    (dat.q_power i.val).choose_spec.choose_spec.2
  have hlo := normalized_lower_circular d hd A B hB a.p b hb f n a.q hqn a.q_two_le a.w0_pos
    (Nat.zero_lt_of_lt a.K_pos) a.v0_pos a.theta_pos hHr a.F0_pos.le a.A_pos.le a.wstar_pos
    a.wstar_lower hU0 hU1 hshare hcount selection hdet'
  have hlo' : -1 + U * ((a.A_param : ℝ) * (1 - a.eta)) + (1 - U) * Analytic.actualMean a H -
      arithErrorOf U a ≤
      Real.log ‖(circularSelectedMinor d a.K a.w0 a.v0 a.theta a.F0 (H : ℝ) A B a.p a.q selection).det‖ /
        ((Analytic.actualRowCount a (H : ℝ) : ℝ) * (H : ℝ)) := by
    refine le_trans (le_of_eq ?_) hlo
    unfold arithErrorOf Analytic.actualMean
    ring
  exact determinant_bounds_inconsistent nu U a.theta ((a.A_param : ℝ) * (1 - a.eta))
    (Analytic.actualMean a H) (arithErrorOf U a) (Analytic.analyticError a)
    (Analytic.analyticRemainder a H) (Analytic.collisionRate a H) _
    hnu1 hU0 hU1 hx hmean.1 hmean.2 (by linarith) (by linarith) hlo' hu

end Assembly

/-- From `q = c * b ^ n`, `1 ≤ c`, and `c ≤ q ^ δ`, deduce `(1 - δ) * log q ≤ n * log b`. -/
theorem base_share_of_cofactor_le {b c n : ℕ} {δ : ℝ} (hb : 2 ≤ b) (hc : 1 ≤ c)
    (hco : (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ) :
    (1 - δ) * Real.log ((c * b ^ n : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (b : ℝ) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hbn0 : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb0 n
  have hq0 : (0 : ℝ) < ((c * b ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_pos hc0 hbn0
  have hlogc : Real.log (c : ℝ) ≤ δ * Real.log ((c * b ^ n : ℕ) : ℝ) := by
    have h := Real.log_le_log hc0 hco
    rwa [Real.log_rpow hq0] at h
  have hlogq : Real.log ((c * b ^ n : ℕ) : ℝ) =
      Real.log (c : ℝ) + (n : ℝ) * Real.log (b : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hc0.ne' hbn0.ne', Real.log_pow]
  linarith

/-- **Core Moving-Centre Fixed-Base Partly Smooth Theorem over `ℤ[√(-d)]`:**
For any `d ≥ 1`, any real `ξ`, and nonzero `A, B ∈ ℤ[√(-d)]` with
`Complex.exp ((2 √d i) * ξ) = φ A / φ B` not a root of unity, `ξ` satisfies
`FixedBaseLowerBound ξ b` for every base `b ≥ 2`. -/
theorem fixedBase_moving_centre {d : ℕ} (hd : 1 ≤ d) {ξ : ℝ}
    {A B : Zsqrtd (-(d : ℤ))} (hA : A ≠ 0) (hB : B ≠ 0)
    (hexp : Complex.exp (zsqrtdToComplex d (zsqrtdScale d) * (ξ : ℂ)) =
      zsqrtdToComplex d A / zsqrtdToComplex d B)
    (hrou : ∀ N : ℕ, 0 < N → (zsqrtdToComplex d A / zsqrtdToComplex d B) ^ N ≠ 1)
    {b : ℕ} (hb : 2 ≤ b) :
    FixedBaseLowerBound ξ b := by
  intro δ ν hδ0 hδ1 hν
  by_contra h
  push Not at h
  have hbad : BadPartlySmooth ξ b ν (1 - δ) := by
    intro Q
    obtain ⟨c, n, hc, hQ, hco, p, hp⟩ := h Q
    exact ⟨p, c * b ^ n, hQ, hp, c, n, rfl, base_share_of_cofactor_le hb hc hco⟩
  have hnuU : 2 < ν + (1 - δ) := by linarith
  obtain ⟨dat⟩ := exists_partlySmoothData ξ b ν (1 - δ) Arithmetic.lcmConstant
    Analytic.collisionConstant (scaledCircularRadius d ξ) (circularHeight d B)
    hnuU Arithmetic.lcmConstant_pos Analytic.collisionConstant_pos
    (one_le_scaledCircularRadius hd ξ) (circularHeight_nonneg hd hB) hbad
  exact no_circular_partlySmoothData hd hA hB hb hexp hrou
    (by linarith) (by linarith) hnuU dat

end ArctanPartlySmooth
