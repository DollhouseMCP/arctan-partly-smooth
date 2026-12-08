import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison kernel for partly smooth Diophantine approximation

Retains the uncancelled mean row weight `(1 - U) * mean` (`U = 1 - δ`) in the
determinant comparison, closing both the collision branch and the Taylor branch
at the effective exponent `ν + U > 2` (equivalently `ν > 1 + δ`).
-/

set_option autoImplicit false

namespace ArctanPartlySmooth

/-- The vendored parameter gap at the effective exponent `ν + U` equals the
partly smooth gap at exponent `ν` with base share `U = 1 - δ`. -/
theorem effective_exponent_gap (ν U x θ : ℝ) :
    ν * (x - θ) - (1 - U * x - (1 - U) * θ) =
      (ν + U) * (x - θ) - (1 - θ) := by
  ring

/-- Retaining the mean row weight `(1 - U) * mean` closes both branches of the
simultaneous determinant comparison. -/
theorem determinant_bounds_inconsistent
    (ν U θ x mean ear ean errn col value : ℝ)
    (hν : 1 ≤ ν) (hU : 0 ≤ U) (hU₁ : U ≤ 1)
    (hx : 0 ≤ x) (hmean₀ : 0 ≤ mean) (hmean : mean ≤ θ)
    (hgap : ear + ean + errn < (ν + U) * (x - θ) - (1 - θ))
    (hcol : 1 + ear + ean + errn < col)
    (hlo : -1 + U * x + (1 - U) * mean - ear ≤ value)
    (hhi : value ≤ ean + errn + max (-col) (-ν * (x - mean))) : False := by
  rcases le_total (-col) (-ν * (x - mean)) with h | h
  · rw [max_eq_right h] at hhi
    have hgap' : ear + ean + errn < ν * (x - θ) - (1 - U * x - (1 - U) * θ) := by
      rw [effective_exponent_gap]
      exact hgap
    have hnonneg := mul_nonneg (show 0 ≤ ν - 1 + U by linarith) (sub_nonneg.mpr hmean)
    nlinarith only [hhi, hlo, hgap', hnonneg]
  · rw [max_eq_left h] at hhi
    linarith only [hhi, hlo, hcol, mul_nonneg hU hx, mul_nonneg (sub_nonneg.mpr hU₁) hmean₀]

end ArctanPartlySmooth
