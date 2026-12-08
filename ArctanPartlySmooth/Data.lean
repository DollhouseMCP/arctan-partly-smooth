-- Adapted from MuBLog/Param/Data.lean & MuBLog/PartlySmooth/Data.lean (Apache-2.0)
-- for arbitrary real targets `ξ : ℝ`, radius `R0`, and height `logDen`.
import RationalLogParameters

/-!
# Parameter and denominator selection for partly smooth approximations

Given any real target `ξ`, base `b ≥ 2`, share `U = 1 - δ`, and a cofinal sequence of
partly smooth bad approximations at exponent `ν` (`ν + U > 2`), chooses separated
interpolation geometry at the effective exponent `ν + U > 2` with arbitrary radius
parameter `R0 ≥ 1` and base-clearing height `logDen ≥ 0`.
-/

set_option autoImplicit false

namespace ArctanPartlySmooth

open OAI.PiExponent RationalLogReview Filter

/-- Cofinal sequence of partly smooth base-`b` approximations of `ξ` at exponent `ν`
with base share `U`. -/
def BadPartlySmooth (ξ : ℝ) (b : ℕ) (nu U : ℝ) : Prop :=
  ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ, Q ≤ q ∧
    |ξ - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu) ∧
    ∃ f e : ℕ, q = f * b ^ e ∧ U * Real.log (q : ℝ) ≤ (e : ℝ) * Real.log (b : ℝ)

/-- Successive selection from a cofinal family of good pairs `(p, q)`. -/
private theorem exists_successive_good (Good : ℤ × ℕ → Prop)
    (hgood : ∀ X : ℝ, ∃ a : ℤ × ℕ, Good a ∧ 2 ≤ a.2 ∧ X < Real.log a.2)
    (T : List ℝ → ℝ) :
    ∃ p : ℕ → ℤ, ∃ q : ℕ → ℕ, ∀ n,
      Good (p n, q n) ∧ 2 ≤ q n ∧ 1 ≤ Nat.ceil (Real.log (q n)) ∧
      T (((List.range n).reverse).map (fun i => ((Nat.ceil (Real.log (q i))) : ℝ))) <
        ((Nat.ceil (Real.log (q n))) : ℝ) := by
  classical
  let wt : ℤ × ℕ → ℝ := fun a => (Nat.ceil (Real.log a.2) : ℝ)
  have hex (L : List (ℤ × ℕ)) :
      ∃ a : ℤ × ℕ, (Good a ∧ 2 ≤ a.2 ∧ 1 ≤ Nat.ceil (Real.log a.2)) ∧ T (L.map wt) < wt a := by
    obtain ⟨a, ha, hq2, hlog⟩ := hgood (max 1 (T (L.map wt)))
    have hceil : Real.log a.2 ≤ (Nat.ceil (Real.log a.2) : ℝ) := Nat.le_ceil _
    have hone : 1 < (Nat.ceil (Real.log a.2) : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlog hceil)
    have hnat : 1 ≤ Nat.ceil (Real.log a.2) := by exact_mod_cast le_of_lt hone
    exact ⟨a, ⟨ha, hq2, hnat⟩, lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlog hceil)⟩
  let next : List (ℤ × ℕ) → ℤ × ℕ := fun L => (hex L).choose
  have hnext (L : List (ℤ × ℕ)) :
      (Good (next L) ∧ 2 ≤ (next L).2 ∧ 1 ≤ Nat.ceil (Real.log (next L).2)) ∧
      T (L.map wt) < wt (next L) := (hex L).choose_spec
  let hist : ℕ → List (ℤ × ℕ) := Nat.rec [] (fun _ L => next L :: L)
  let a : ℕ → ℤ × ℕ := fun n => next (hist n)
  have hhist (n : ℕ) : hist n = (List.range n).reverse.map a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change a n :: hist n = (List.range (n + 1)).reverse.map a
      rw [ih]
      simp [List.range_succ, List.reverse_append]
  refine ⟨fun n => (a n).1, fun n => (a n).2, fun n => ?_⟩
  have hg := (hnext (hist n)).1
  refine ⟨hg.1, hg.2.1, hg.2.2, ?_⟩
  have hb := (hnext (hist n)).2
  have hmap : (hist n).map wt = (List.range n).reverse.map (wt ∘ a) := by
    rw [hhist, List.map_map]
  rw [hmap] at hb
  exact hb

/-- Normalized separated successive selection from a cofinal good family. -/
private theorem exists_normalized_good (Good : ℤ × ℕ → Prop)
    (hgood : ∀ X : ℝ, ∃ a : ℤ × ℕ, Good a ∧ 2 ≤ a.2 ∧ X < Real.log a.2)
    (X D : ℝ) :
    ∃ p : ℕ → ℤ, ∃ q : ℕ → ℕ, ∃ w : ℕ → ℝ,
      w 0 = 1 ∧ (∀ n, w (n + 1) = (Nat.ceil (Real.log (q n)) : ℝ)) ∧
      (∀ n, Good (p n, q n) ∧ 2 ≤ q n ∧ X < w (n + 1)) ∧
      (∀ i, 1 ≤ w i) ∧
      ∀ i, 1 ≤ i → D * (∏ j ∈ Finset.range i, w j) < w i := by
  let T : List ℝ → ℝ := fun L => max X (D * L.prod)
  obtain ⟨p, q, hsel⟩ := exists_successive_good Good hgood T
  let w : ℕ → ℝ := fun
    | 0 => 1
    | n + 1 => (Nat.ceil (Real.log (q n)) : ℝ)
  have hw0 : w 0 = 1 := rfl
  have hwn (n : ℕ) : w (n + 1) = (Nat.ceil (Real.log (q n)) : ℝ) := rfl
  have hprod (n : ℕ) :
      (((List.range n).reverse).map (fun i => ((Nat.ceil (Real.log (q i))) : ℝ))).prod =
        ∏ j ∈ Finset.range (n + 1), w j := by
    induction n with
    | zero => simp [w]
    | succ n ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton, ih]
      rw [Finset.prod_range_succ (n := n + 1), hwn]
      ring
  refine ⟨p, q, w, hw0, hwn, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(hsel n).1, (hsel n).2.1, ?_⟩
    exact lt_of_le_of_lt (le_max_left _ _) (hsel n).2.2.2
  · intro i
    cases i with
    | zero => simp [w]
    | succ n =>
      rw [hwn]
      exact_mod_cast (hsel n).2.2.1
  · intro i hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have hstep := (hsel n).2.2.2
    rw [← hwn n] at hstep
    have hD : D * (((List.range n).reverse).map
        (fun j => ((Nat.ceil (Real.log (q j))) : ℝ))).prod < w (n + 1) :=
      lt_of_le_of_lt (le_max_right _ _) hstep
    simpa only [hprod n] using hD

/-- Selected geometry at `ν + U` paired with actual partly smooth approximations of `ξ` at `ν`. -/
structure PartlySmoothData (ξ : ℝ) (b : ℕ) (nu U Lambda c R0 logDen : ℝ) where
  sel : Parameters.SelectedParameters (0 : ℝ) (nu + U) Lambda c R0 logDen
  p : ℕ → ℤ
  approximations : ∀ n, |ξ - (p n : ℝ) / sel.q n| ≤ (sel.q n : ℝ) ^ (-nu)
  q_power : ∀ n, ∃ f e : ℕ, sel.q n = f * b ^ e ∧
    U * Real.log (sel.q n) ≤ (e : ℝ) * Real.log b

theorem exists_partlySmoothData (ξ : ℝ) (b : ℕ) (nu U Lambda c R0 logDen : ℝ)
    (hnu : 2 < nu + U) (hLambda : 0 < Lambda) (hc : 0 < c)
    (hR0 : 1 ≤ R0) (hlogDen : 0 ≤ logDen)
    (hbad : BadPartlySmooth ξ b nu U) :
    Nonempty (PartlySmoothData ξ b nu U Lambda c R0 logDen) := by
  classical
  obtain ⟨d⟩ := Parameters.exists_fixed_parameters (nu + U) Lambda c R0 logDen
    hnu hLambda hc hR0 hlogDen
  have hS : 0 ≤ Parameters.weightErrorCoefficient (nu + U) d.base.theta R0 d.K :=
    Parameters.weightErrorCoefficient_nonneg (nu + U) d.base.theta R0 d.K
      (by linarith) d.base.theta_pos hR0 d.K_pos
  obtain ⟨X, hX, hXmargin⟩ := exists_uniform_weight_error_margin d.m Lambda
    (Parameters.weightErrorCoefficient (nu + U) d.base.theta R0 d.K)
    (d.epsilon / 3) hLambda hS (div_pos d.epsilon_pos (by norm_num))
  let Good : ℤ × ℕ → Prop := fun a =>
    |ξ - (a.1 : ℝ) / a.2| ≤ (a.2 : ℝ) ^ (-nu) ∧
      ∃ f e : ℕ, a.2 = f * b ^ e ∧ U * Real.log (a.2 : ℝ) ≤ (e : ℝ) * Real.log (b : ℝ)
  have hgood : ∀ X : ℝ, ∃ a : ℤ × ℕ, Good a ∧ 2 ≤ a.2 ∧ X < Real.log a.2 := by
    intro X
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp X)
    obtain ⟨p, q, hq, happrox, hpower⟩ := hbad (max 2 N)
    have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
    have hNq : N ≤ q := le_trans (le_max_right _ _) hq
    have hexp : Real.exp X < (q : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hNq)
    have hlog : X < Real.log q := by simpa using Real.log_lt_log (Real.exp_pos X) hexp
    exact ⟨(p, q), ⟨happrox, hpower⟩, hq2, hlog⟩
  obtain ⟨p, q, w, hw0, hwlog, happ, hw1, hgrowth⟩ := exists_normalized_good Good hgood X
    (OAI.PiExponentApprox.weightSeparationFactor d.m
      (interpolationSeparationConstant d.m d.sigma) d.w0 d.v0 d.base.theta)
  obtain ⟨wstar, hwstarX, hwstarLower, hwstarAttained⟩ :=
    exists_minimum_weight d.m d.m_pos (fun i : Fin d.m => w (i.val + 1)) X
      (fun i => (happ i.val).2.2)
  have hwstar : 0 < wstar := lt_of_lt_of_le zero_lt_one (le_trans hX hwstarX.le)
  let sel : Parameters.SelectedParameters (0 : ℝ) (nu + U) Lambda c R0 logDen := {
    toFixedParameters := d, p := fun _ => 0, q := q, w := w, wstar := wstar,
    w_zero := hw0, w_log := hwlog,
    approximations := fun n => ⟨(happ n).2.1, by
      simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _⟩,
    w_one_le := hw1, weight_growth := fun i hi _ => hgrowth i hi,
    wstar_pos := hwstar, wstar_lower := hwstarLower, wstar_attained := hwstarAttained,
    weight_margin := hXmargin wstar (fun i : Fin d.m => w (i.val + 1)) hwstarX hwstarLower }
  exact ⟨{
    sel := sel
    p := p
    approximations := fun n => (happ n).1.1
    q_power := fun n => (happ n).1.2 }⟩

end ArctanPartlySmooth
