import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Imaginary-quadratic integer rings `ℤ[√(-d)]` and circular-logarithm centres

For every integer `d ≥ 1`, embeds `Zsqrtd (-(d : ℤ))` (`ℤ[√(-d)]`, with `d = 1`
giving the Gaussian integers `ℤ[i]`) into `ℂ` via `⟨x, y⟩ ↦ x + y √d i`, and establishes:
* discreteness (`1 ≤ ‖zsqrtdToComplex d z‖` for every nonzero `z : Zsqrtd (-(d : ℤ))`),
  with zero Galois-conjugate loss because `ℚ(√(-d))` has a single Archimedean place;
* the exact arctangent exponential identity
  `Complex.exp (2 * I * arctan(a √d / b)) = (b + a √d i) / (b - a √d i)`;
* the elementary non-root-of-unity criterion for rational arctangents `arctan(a / b)`
  with `a ≠ 0`, `b ≠ 0`, `|a| ≠ |b|`.
-/

set_option autoImplicit false

namespace ArctanPartlySmooth

open scoped BigOperators

/-- Ring embedding `ℤ[√(-d)] →+* ℂ` sending `⟨x, y⟩ ↦ x + y √d i`. -/
noncomputable def zsqrtdToComplex (d : ℕ) : Zsqrtd (-(d : ℤ)) →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * ((Real.sqrt d : ℝ) : ℂ) * Complex.I
  map_one' := by simp
  map_mul' z w := by
    have hsq : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
      exact Complex.ofReal_natCast d
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast]
    calc ((z.re : ℂ) * (w.re : ℂ) + -(d : ℂ) * (z.im : ℂ) * (w.im : ℂ)) +
          ((z.re : ℂ) * (w.im : ℂ) + (z.im : ℂ) * (w.re : ℂ)) *
            ((Real.sqrt d : ℝ) : ℂ) * Complex.I
        = (z.re : ℂ) * (w.re : ℂ) +
            (z.im : ℂ) * (w.im : ℂ) * (((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ)) *
              (Complex.I * Complex.I) +
            ((z.re : ℂ) * (w.im : ℂ) + (z.im : ℂ) * (w.re : ℂ)) *
              ((Real.sqrt d : ℝ) : ℂ) * Complex.I := by
          rw [hsq, Complex.I_mul_I]
          ring
      _ = ((z.re : ℂ) + (z.im : ℂ) * ((Real.sqrt d : ℝ) : ℂ) * Complex.I) *
            ((w.re : ℂ) + (w.im : ℂ) * ((Real.sqrt d : ℝ) : ℂ) * Complex.I) := by
          ring
  map_zero' := by simp
  map_add' z w := by
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]
    ring

theorem zsqrtdToComplex_apply (d : ℕ) (z : Zsqrtd (-(d : ℤ))) :
    zsqrtdToComplex d z = (z.re : ℂ) + (z.im : ℂ) * ((Real.sqrt d : ℝ) : ℂ) * Complex.I :=
  rfl

@[simp] theorem zsqrtdToComplex_re (d : ℕ) (z : Zsqrtd (-(d : ℤ))) :
    (zsqrtdToComplex d z).re = (z.re : ℝ) := by
  simp [zsqrtdToComplex]

@[simp] theorem zsqrtdToComplex_im (d : ℕ) (z : Zsqrtd (-(d : ℤ))) :
    (zsqrtdToComplex d z).im = (z.im : ℝ) * Real.sqrt d := by
  simp [zsqrtdToComplex]

theorem zsqrtdToComplex_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (zsqrtdToComplex d) := by
  intro z w h
  have hre : (z.re : ℝ) = (w.re : ℝ) := by
    simpa [zsqrtdToComplex_re] using congrArg Complex.re h
  have him : (z.im : ℝ) * Real.sqrt d = (w.im : ℝ) * Real.sqrt d := by
    simpa [zsqrtdToComplex_im] using congrArg Complex.im h
  have hsqrt : Real.sqrt d ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))).ne'
  have hreZ : z.re = w.re := by exact_mod_cast hre
  have himZ : z.im = w.im := by exact_mod_cast mul_right_cancel₀ hsqrt him
  exact Zsqrtd.ext hreZ himZ

theorem zsqrtdToComplex_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) (z : Zsqrtd (-(d : ℤ))) :
    zsqrtdToComplex d z = 0 ↔ z = 0 := by
  constructor
  · intro h
    exact zsqrtdToComplex_injective hd (h.trans (map_zero _).symm)
  · rintro rfl
    exact map_zero _

/-- Exact squared complex norm in `ℤ[√(-d)]`: `‖x + y √d i‖^2 = x^2 + d y^2`. -/
theorem norm_zsqrtdToComplex_sq (d : ℕ) (z : Zsqrtd (-(d : ℤ))) :
    ‖zsqrtdToComplex d z‖ ^ 2 = (z.re : ℝ) ^ 2 + (d : ℝ) * (z.im : ℝ) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, zsqrtdToComplex_re, zsqrtdToComplex_im]
  have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
  calc (z.re : ℝ) * (z.re : ℝ) + (z.im : ℝ) * Real.sqrt d * ((z.im : ℝ) * Real.sqrt d)
      = (z.re : ℝ) ^ 2 + (Real.sqrt d * Real.sqrt d) * (z.im : ℝ) ^ 2 := by ring
    _ = (z.re : ℝ) ^ 2 + (d : ℝ) * (z.im : ℝ) ^ 2 := by rw [hsq]

/-- Discreteness of `ℤ[√(-d)]` in `ℂ` (`d ≥ 1`): every nonzero element has norm `≥ 1`. -/
theorem one_le_norm_zsqrtdToComplex {d : ℕ} (hd : 1 ≤ d) {z : Zsqrtd (-(d : ℤ))} (hz : z ≠ 0) :
    1 ≤ ‖zsqrtdToComplex d z‖ := by
  have hsq : 1 ≤ ‖zsqrtdToComplex d z‖ ^ 2 := by
    rw [norm_zsqrtdToComplex_sq]
    have hnot : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (Zsqrtd.ext h.1 h.2)
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rcases hnot with hre | him
    · have h1 : (1 : ℝ) ≤ (z.re : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ z.re ^ 2 := by nlinarith [Int.one_le_abs hre, sq_abs z.re]
        exact_mod_cast this
      have h2 : 0 ≤ (d : ℝ) * (z.im : ℝ) ^ 2 := by positivity
      linarith
    · have h1 : (1 : ℝ) ≤ (z.im : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ z.im ^ 2 := by nlinarith [Int.one_le_abs him, sq_abs z.im]
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ (d : ℝ) * (z.im : ℝ) ^ 2 := by nlinarith
      have h3 : 0 ≤ (z.re : ℝ) ^ 2 := sq_nonneg _
      linarith
  have hn : 0 ≤ ‖zsqrtdToComplex d z‖ := norm_nonneg _
  nlinarith

/-- The pure-imaginary scale `2 √(-d) ∈ ℤ[√(-d)]`. -/
def zsqrtdScale (d : ℕ) : Zsqrtd (-(d : ℤ)) := ⟨0, 2⟩

theorem zsqrtdToComplex_scale (d : ℕ) :
    zsqrtdToComplex d (zsqrtdScale d) = 2 * ((Real.sqrt d : ℝ) : ℂ) * Complex.I := by
  simp [zsqrtdToComplex, zsqrtdScale]

/-- Exact circular-logarithm exponential identity:
`exp (2 i arctan(a √d / b)) = (b + a √d i) / (b - a √d i)` for every `a : ℤ` and `b > 0`. -/
theorem exp_two_mul_I_arctan {d : ℕ} (_hd : 1 ≤ d) (a : ℤ) {b : ℕ} (hb : 0 < b) :
    Complex.exp (2 * Complex.I * (Real.arctan ((a : ℝ) * Real.sqrt d / (b : ℝ)) : ℂ)) =
      zsqrtdToComplex d ⟨(b : ℤ), a⟩ / zsqrtdToComplex d ⟨(b : ℤ), -a⟩ := by
  set t : ℝ := (a : ℝ) * Real.sqrt d / (b : ℝ)
  set θ : ℝ := Real.arctan t
  have hcos_pos : 0 < Real.cos θ := Real.cos_arctan_pos t
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hcos_pos.ne'
  have hb_ne : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hbR_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hsin : Real.sin θ = t * Real.cos θ := by
    have htan : Real.tan θ = t := Real.tan_arctan t
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcos_pos.ne').mp htan
  have hplus : Complex.exp ((θ : ℂ) * Complex.I) =
      ((Real.cos θ : ℂ) / (b : ℂ)) * zsqrtdToComplex d ⟨(b : ℤ), a⟩ := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin, zsqrtdToComplex_apply]
    simp only [Int.cast_natCast, t, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_natCast]
    field_simp [hb_ne]
  have hminus : Complex.exp (-((θ : ℂ) * Complex.I)) =
      ((Real.cos θ : ℂ) / (b : ℂ)) * zsqrtdToComplex d ⟨(b : ℤ), -a⟩ := by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, hsin, zsqrtdToComplex_apply]
    simp only [Int.cast_natCast, Int.cast_neg, t, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
    field_simp [hb_ne]
  have hBne : zsqrtdToComplex d ⟨(b : ℤ), -a⟩ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [zsqrtdToComplex_re, Complex.zero_re, Int.cast_natCast] at hre
    exact hbR_ne hre
  have hscale_ne : (Real.cos θ : ℂ) / (b : ℂ) ≠ 0 := div_ne_zero hcos_ne hb_ne
  calc Complex.exp (2 * Complex.I * (θ : ℂ))
      = Complex.exp (((θ : ℂ) * Complex.I) - (-((θ : ℂ) * Complex.I))) := by
        congr 1; ring
    _ = Complex.exp ((θ : ℂ) * Complex.I) / Complex.exp (-((θ : ℂ) * Complex.I)) :=
        Complex.exp_sub _ _
    _ = (((Real.cos θ : ℂ) / (b : ℂ)) * zsqrtdToComplex d ⟨(b : ℤ), a⟩) /
          (((Real.cos θ : ℂ) / (b : ℂ)) * zsqrtdToComplex d ⟨(b : ℤ), -a⟩) := by
        rw [hplus, hminus]
    _ = zsqrtdToComplex d ⟨(b : ℤ), a⟩ / zsqrtdToComplex d ⟨(b : ℤ), -a⟩ :=
        mul_div_mul_left _ _ hscale_ne

/-- If `α ≠ 0` is not a root of unity, then `j ↦ α ^ j` is injective on `ℕ`. -/
theorem pow_injective_of_not_root_of_unity {α : ℂ} (hα : α ≠ 0)
    (hrou : ∀ N : ℕ, 0 < N → α ^ N ≠ 1) : Function.Injective (fun j : ℕ => α ^ j) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : α ^ (j - i) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero i hα)
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hij]
    exact hrou (j - i) (Nat.sub_pos_of_lt hlt) hpow
  · have hpow : α ^ (i - j) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero j hα)
      rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hij.symm]
    exact hrou (i - j) (Nat.sub_pos_of_lt hgt) hpow

/-- For `a, b ∈ ℤ` with `a ≠ 0`, `b ≠ 0`, and `|a| ≠ |b|`, the Gaussian-rational unit
`α = (b + a i) / (b - a i)` is NOT a root of unity. -/
theorem gaussian_unit_not_root_of_unity {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : |a| ≠ |b|) (N : ℕ) (hN : 0 < N) :
    (zsqrtdToComplex 1 ⟨b, a⟩ / zsqrtdToComplex 1 ⟨b, -a⟩) ^ N ≠ 1 := by
  set α : ℂ := zsqrtdToComplex 1 ⟨b, a⟩ / zsqrtdToComplex 1 ⟨b, -a⟩
  intro hpow
  have hBne : zsqrtdToComplex 1 ⟨b, -a⟩ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [zsqrtdToComplex_re, Complex.zero_re] at hre
    exact hb (by exact_mod_cast hre)
  have hAne : zsqrtdToComplex 1 ⟨b, a⟩ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [zsqrtdToComplex_re, Complex.zero_re] at hre
    exact hb (by exact_mod_cast hre)
  have hα_ne : α ≠ 0 := div_ne_zero hAne hBne
  have hα_int : IsIntegral ℤ α := by
    refine ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hpow]
  have hαinv_eq : α⁻¹ = α ^ (N - 1) := by
    apply mul_left_cancel₀ hα_ne
    rw [mul_inv_cancel₀ hα_ne, ← pow_succ', Nat.sub_add_cancel hN, hpow]
  have hαinv_int : IsIntegral ℤ α⁻¹ := hαinv_eq ▸ hα_int.pow (N - 1)
  have hsum_int : IsIntegral ℤ (α + α⁻¹) := hα_int.add hαinv_int
  have hden_pos : (0 : ℤ) < b ^ 2 + a ^ 2 := by nlinarith [sq_pos_of_ne_zero hb, sq_pos_of_ne_zero ha]
  have hden_ne : ((b ^ 2 + a ^ 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hsum_eq : α + α⁻¹ = (((2 * (b ^ 2 - a ^ 2) : ℚ) / (b ^ 2 + a ^ 2 : ℚ) : ℚ) : ℂ) := by
    have hA : zsqrtdToComplex 1 ⟨b, a⟩ = (b : ℂ) + (a : ℂ) * Complex.I := by
      simp [zsqrtdToComplex]
    have hB : zsqrtdToComplex 1 ⟨b, -a⟩ = (b : ℂ) - (a : ℂ) * Complex.I := by
      simp [zsqrtdToComplex, sub_eq_add_neg]
    have hAB : ((b : ℂ) + (a : ℂ) * Complex.I) * ((b : ℂ) - (a : ℂ) * Complex.I) =
        (b : ℂ) ^ 2 + (a : ℂ) ^ 2 := by
      linear_combination -(a : ℂ) ^ 2 * Complex.I_mul_I
    have hA_ne' : (b : ℂ) + (a : ℂ) * Complex.I ≠ 0 := hA ▸ hAne
    have hB_ne' : (b : ℂ) - (a : ℂ) * Complex.I ≠ 0 := hB ▸ hBne
    have hBA_ne : (b : ℂ) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
    dsimp only [α]
    rw [hA, hB, inv_div, div_add_div _ _ hB_ne' hA_ne']
    have hnum : ((b : ℂ) + (a : ℂ) * Complex.I) * ((b : ℂ) + (a : ℂ) * Complex.I) +
        ((b : ℂ) - (a : ℂ) * Complex.I) * ((b : ℂ) - (a : ℂ) * Complex.I) =
        2 * ((b : ℂ) ^ 2 - (a : ℂ) ^ 2) := by
      linear_combination 2 * (a : ℂ) ^ 2 * Complex.I_mul_I
    rw [hnum, show ((b : ℂ) - (a : ℂ) * Complex.I) * ((b : ℂ) + (a : ℂ) * Complex.I) =
        (b : ℂ) ^ 2 + (a : ℂ) ^ 2 by rw [mul_comm]; exact hAB]
    push_cast
    ring
  rw [hsum_eq] at hsum_int
  have hq_int : IsIntegral ℤ ((2 * (b ^ 2 - a ^ 2) : ℚ) / (b ^ 2 + a ^ 2 : ℚ)) := by
    exact (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp hsum_int
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  have hdvdZ : b ^ 2 + a ^ 2 ∣ 2 * (b ^ 2 - a ^ 2) := by
    refine ⟨k, ?_⟩
    have hk' : ((k : ℚ)) * (b ^ 2 + a ^ 2 : ℚ) = (2 * (b ^ 2 - a ^ 2) : ℚ) := by
      have hdenQ : ((b ^ 2 + a ^ 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      have hkeq : (k : ℚ) = (2 * (b ^ 2 - a ^ 2) : ℚ) / (b ^ 2 + a ^ 2 : ℚ) := by
        simpa using hk
      rw [hkeq, div_mul_cancel₀ _ (by simpa using hdenQ)]
    have hk'' : (b ^ 2 + a ^ 2 : ℚ) * (k : ℚ) = (2 * (b ^ 2 - a ^ 2) : ℚ) := by linarith
    exact_mod_cast hk''.symm
  -- Reduce by g = gcd(|a|, |b|)
  let g : ℕ := Nat.gcd a.natAbs b.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b.natAbs (Int.natAbs_pos.mpr ha)
  let a' : ℕ := a.natAbs / g
  let b' : ℕ := b.natAbs / g
  have ha_eq : a.natAbs = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hb_eq : b.natAbs = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
  have ha'_pos : 0 < a' := by
    have : 0 < a.natAbs := Int.natAbs_pos.mpr ha
    rw [ha_eq] at this
    exact Nat.pos_of_mul_pos_left this
  have hb'_pos : 0 < b' := by
    have : 0 < b.natAbs := Int.natAbs_pos.mpr hb
    rw [hb_eq] at this
    exact Nat.pos_of_mul_pos_left this
  have hne' : a' ≠ b' := by
    intro heq
    apply hne
    have hna : a.natAbs = b.natAbs := by rw [ha_eq, hb_eq, heq]
    have : (a.natAbs : ℤ) = (b.natAbs : ℤ) := by exact_mod_cast hna
    simpa [Int.natCast_natAbs] using this
  have hdvd4a : b ^ 2 + a ^ 2 ∣ 4 * a ^ 2 := by
    have h1 : b ^ 2 + a ^ 2 ∣ 2 * (b ^ 2 + a ^ 2) := dvd_mul_left _ _
    have h2 : b ^ 2 + a ^ 2 ∣ 2 * (b ^ 2 + a ^ 2) - 2 * (b ^ 2 - a ^ 2) := dvd_sub h1 hdvdZ
    convert h2 using 1
    ring
  have hdvd4aN : b.natAbs ^ 2 + a.natAbs ^ 2 ∣ 4 * a.natAbs ^ 2 := by
    have h1 : ((b.natAbs ^ 2 + a.natAbs ^ 2 : ℕ) : ℤ) = b ^ 2 + a ^ 2 := by
      push_cast; rw [sq_abs, sq_abs]
    have h2 : ((4 * a.natAbs ^ 2 : ℕ) : ℤ) = 4 * a ^ 2 := by
      push_cast; rw [sq_abs]
    rw [← Int.natCast_dvd_natCast, h1, h2]
    exact hdvd4a
  have hdvd_red : b' ^ 2 + a' ^ 2 ∣ 4 * a' ^ 2 := by
    have hmul : g ^ 2 * (b' ^ 2 + a' ^ 2) ∣ g ^ 2 * (4 * a' ^ 2) := by
      have e1 : b.natAbs ^ 2 + a.natAbs ^ 2 = g ^ 2 * (b' ^ 2 + a' ^ 2) := by
        rw [ha_eq, hb_eq]; ring
      have e2 : 4 * a.natAbs ^ 2 = g ^ 2 * (4 * a' ^ 2) := by
        rw [ha_eq]; ring
      rwa [← e1, ← e2]
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hg_pos.ne')).mp hmul
  have hcop_sq : Nat.Coprime (b' ^ 2 + a' ^ 2) (a' ^ 2) := by
    have hba : Nat.Coprime (b' ^ 2) (a' ^ 2) := (hcop.symm.pow_left 2).pow_right 2
    exact (Nat.coprime_add_self_right.mpr hba.symm).symm
  have hdvd4 : b' ^ 2 + a' ^ 2 ∣ 4 := hcop_sq.dvd_of_dvd_mul_right hdvd_red
  have hle4 : b' ^ 2 + a' ^ 2 ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have hge5 : 5 ≤ b' ^ 2 + a' ^ 2 := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : 2 ≤ b' := by omega
      nlinarith
    · have : 2 ≤ a' := by omega
      nlinarith
  omega

end ArctanPartlySmooth
