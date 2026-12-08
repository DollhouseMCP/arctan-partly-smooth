-- Adapted from MuBLog/PartlySmooth/Determinant.lean & Normalized.lean (Apache-2.0),
-- generalized from `ℤ` to `ℤ[√(-d)]` (`Zsqrtd (-(d : ℤ))`) with complex column scales.
import ArctanPartlySmooth.Rows
import ArctanPartlySmooth.Kernel

/-!
# Normalized partly smooth determinant lower bound over `ℤ[√(-d)]`

Uses the pair-exponent divisibility lemma `supported_power_dvd_det` over the commutative
ring `R = Zsqrtd (-(d : ℤ))` (`d ≥ 1`), together with the discreteness bound
`1 ≤ ‖zsqrtdToComplex d z‖` for nonzero `z : Zsqrtd (-(d : ℤ))`, to establish the full
normalized partly smooth lower bound retaining `(1 - U) * meanRowWeight`.
-/

set_option autoImplicit false

open scoped BigOperators
open Matrix OAI.PiExponent InterpolationMatrix MatrixArithmetic

namespace ArctanPartlySmooth

/-! ## Generic supported-power determinant divisibility over any commutative ring `R` -/

theorem supported_power_dvd_det {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J]
    (b : R) (L : ℕ) (e : I → J → ℕ) (c : I → J → R) (v : J → I → R)
    (hL : ∀ f : I → J, Function.Injective f → (∀ i, c i (f i) ≠ 0) →
      L ≤ ∑ i, e i (f i)) :
    b ^ L ∣ Matrix.det (fun i => ∑ j, (b ^ e i j * c i j) • v j) := by
  classical
  let D := (Matrix.detRowAlternating : (I → R) [⋀^I]→ₗ[R] R)
  change b ^ L ∣ D.toMultilinearMap (fun i => ∑ j, (b ^ e i j * c i j) • v j)
  rw [D.toMultilinearMap.map_sum]
  refine Finset.dvd_sum (fun f _ => ?_)
  change b ^ L ∣ D (fun i => (b ^ e i (f i) * c i (f i)) • v (f i))
  rw [D.map_smul_univ, smul_eq_mul]
  by_cases hc : ∀ i, c i (f i) ≠ 0
  swap
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    have hz : (∏ j, b ^ e j (f j) * c j (f j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hz]
  by_cases hf : Function.Injective f
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow b (hL f hf hc)) _) _
  · obtain ⟨i, k, hik, hne⟩ := Function.not_injective_iff.mp hf
    have H : D (fun i => v (f i)) = 0 :=
      D.map_eq_zero_of_eq _ (congrArg v hik) hne
    simp [H]

/-! ## Labels, costs, and complex row/column scaling -/

abbrev Label {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H : ℝ) :=
  Fin K × ↥(labels w H) × Fin (⌊H / w0⌋₊ + 1)

theorem sum_labels {m K : ℕ} (w : Fin m → ℝ) (w0 H : ℝ) (j : Fin K)
    (f : (Fin m →₀ ℕ) → ℕ → ℂ) :
    (∑ t : Label K w w0 H, if t.1 = j then f t.2.1.1 t.2.2.val else 0) =
      ∑ a ∈ labels w H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1), f a l := by
  classical
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_coe_sort (labels w H) (fun a => ∑ l : Fin (⌊H / w0⌋₊ + 1), f a l.val)]
    apply Finset.sum_congr rfl
    intro a _
    exact Fin.sum_univ_eq_sum_range (fun l => f a l) (⌊H / w0⌋₊ + 1)
  · intro j' _ hne
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ j)).elim

def labelCost {m K : ℕ} {w : Fin m → ℝ} {w0 H : ℝ}
    (n : Fin m → ℕ) (t : Label K w w0 H) : ℕ :=
  cost n t.2.1.1

def rowOffset {m K : ℕ} {v0 θ H : ℝ} {w : Fin m → ℝ}
    (n : Fin m → ℕ) (ρ : Row K v0 θ w H) : ℕ :=
  cost n (fun i => ρ.2.1 i.succ)

noncomputable def circularLabelScalar {m K : ℕ} {w0 v0 θ F H : ℝ}
    (f : Fin m → ℕ) (q : Fin m → ℕ)
    (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H) : ℂ :=
  if t.1 = ρ.1 then
    cofactor f (fun i => ρ.2.1 i.succ) t.2.1.1 *
      clearedScalar (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
        (fun i => ρ.2.1 i.succ) (ρ.2.1 0) t.2.1.1 t.2.2.val
  else 0

noncomputable def circularLabelVector {m K : ℕ} {w0 v0 θ H : ℝ}
    (d : ℕ) (A B : Zsqrtd (-(d : ℤ))) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (t : Label K (logWeights q) w0 H) (σ : Row K v0 θ (logWeights q) H) : ℂ :=
  zsqrtdRFactor d A B K t.1.val ((selection σ).1 0) *
    vectorCoordinate (fun i => zsqrtdToComplex d (zsqrtdScale d) * (p i : ℂ))
      t.1.val t.2.1.1 t.2.2.val ((selection σ).1 0) (fun i => (selection σ).1 i.succ)

theorem clearedCircularMatrix_row_decomposition {m K : ℕ} {w0 v0 θ F H : ℝ}
    (d : ℕ) (hd : 1 ≤ d) (A B : Zsqrtd (-(d : ℤ))) (hB : B ≠ 0)
    (p : Fin m → ℤ) (b : ℕ) (f n q : Fin m → ℕ)
    (hqn : ∀ i, q i = f i * b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    (∀ (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H),
      circularLabelScalar (F := F) f q ρ t ∈ (zsqrtdToComplex d).range) ∧
    (∀ (t : Label K (logWeights q) w0 H) (σ : Row K v0 θ (logWeights q) H),
      circularLabelVector d A B p q selection t σ ∈ (zsqrtdToComplex d).range) ∧
    ∀ (ρ σ : Row K v0 θ (logWeights q) H),
      clearedCircularMatrix (F := F) d A B p q selection ρ σ =
      ∑ t : Label K (logWeights q) w0 H,
        ((b : ℂ) ^ (labelCost n t - rowOffset n ρ) *
          circularLabelScalar (F := F) f q ρ t) *
        circularLabelVector d A B p q selection t σ := by
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  refine ⟨?_, ?_, ?_⟩
  · intro ρ t
    unfold circularLabelScalar
    split
    · exact mem_zsqrtdToComplex_range_of_int
        ((Int.castRingHom ℂ).range.mul_mem
          (cofactor_integer f _ _)
          (clearedScalar_integer _ _ _ _ _ _ fun i =>
            (Nat.sub_le _ _).trans (label_degree hw t.2.1.2 i)))
    · exact (zsqrtdToComplex d).range.zero_mem
  · intro t σ
    unfold circularLabelVector
    apply (zsqrtdToComplex d).range.mul_mem (zsqrtdRFactor_mem d A B K _ _)
    have hvec := vectorCoordinate_zsqrtd d (fun i => zsqrtdScale d * (p i : Zsqrtd (-(d : ℤ))))
      t.1.val t.2.1.1 t.2.2.val ((selection σ).1 0) (fun i => (selection σ).1 i.succ)
    convert hvec using 2
    funext i
    simp [map_mul]
  · intro ρ σ
    rw [selectedMinor_expansion_circular d hd A B hB p b f n q hqn hq hw0 selection ρ σ,
      ← sum_labels (logWeights q) w0 H ρ.1]
    apply Finset.sum_congr rfl
    intro t _
    unfold circularLabelScalar circularLabelVector labelCost rowOffset
    split_ifs with ht
    · rw [ht]
    · simp

theorem clearedCircular_det_exists_on_support {m K : ℕ} {w0 v0 θ F H : ℝ}
    (d : ℕ) (hd : 1 ≤ d) (A B : Zsqrtd (-(d : ℤ))) (hB : B ≠ 0)
    (p : Fin m → ℤ) (b : ℕ) (f n q : Fin m → ℕ)
    (hqn : ∀ i, q i = f i * b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (L : ℕ)
    (hL : ∀ g : Row K v0 θ (logWeights q) H → Label K (logWeights q) w0 H,
      Function.Injective g → (∀ ρ, ∀ i, ρ.2.1 i.succ ≤ (g ρ).2.1.1 i) →
      L ≤ ∑ ρ, (labelCost n (g ρ) - rowOffset n ρ)) :
    ∃ z : Zsqrtd (-(d : ℤ)), (clearedCircularMatrix (F := F) d A B p q selection).det =
      (b : ℂ) ^ L * zsqrtdToComplex d z := by
  classical
  let I := Row K v0 θ (logWeights q) H
  let J := Label K (logWeights q) w0 H
  obtain ⟨hc, hv, hrows⟩ :=
    clearedCircularMatrix_row_decomposition (F := F) d hd A B hB p b f n q hqn hq hw0 selection
  let c (ρ : I) (t : J) : Zsqrtd (-(d : ℤ)) := (hc ρ t).choose
  let v (t : J) (σ : I) : Zsqrtd (-(d : ℤ)) := (hv t σ).choose
  let M : Matrix I I (Zsqrtd (-(d : ℤ))) :=
    fun ρ => ∑ t : J, ((b : Zsqrtd (-(d : ℤ))) ^ (labelCost n t - rowOffset n ρ) * c ρ t) • v t
  have hce (ρ : I) (t : J) :
      zsqrtdToComplex d (c ρ t) = circularLabelScalar (F := F) f q ρ t :=
    (hc ρ t).choose_spec
  have hve (t : J) (σ : I) :
      zsqrtdToComplex d (v t σ) = circularLabelVector d A B p q selection t σ :=
    (hv t σ).choose_spec
  have he (ρ σ : I) : zsqrtdToComplex d (M ρ σ) =
      clearedCircularMatrix (F := F) d A B p q selection ρ σ := by
    simpa only [M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      map_pow, map_natCast, hce, hve] using (hrows ρ σ).symm
  have hmatrix : M.map (zsqrtdToComplex d) =
      clearedCircularMatrix (F := F) d A B p q selection :=
    Matrix.ext he
  have hs (g : I → J) (hg : Function.Injective g) (hnz : ∀ ρ, c ρ (g ρ) ≠ 0) :
      L ≤ ∑ ρ, (labelCost n (g ρ) - rowOffset n ρ) := by
    apply hL g hg
    intro ρ i
    by_contra! h
    have hzero : circularLabelScalar (F := F) f q ρ (g ρ) = 0 := by
      unfold circularLabelScalar
      split
      · unfold clearedScalar
        split
        · have hprod : (∏ j : Fin m, (((g ρ).2.1.1 j).choose (ρ.2.1 j.succ) : ℂ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero])
          rw [hprod, mul_zero, zero_mul, mul_zero]
        · simp
      · simp
    have hp : zsqrtdToComplex d (c ρ (g ρ)) = 0 := (hce ρ (g ρ)).trans hzero
    exact hnz ρ ((zsqrtdToComplex_eq_zero_iff hd _).mp hp)
  obtain ⟨z, hz⟩ := supported_power_dvd_det (b : Zsqrtd (-(d : ℤ))) L
    (fun ρ t => labelCost n t - rowOffset n ρ) c v hs
  refine ⟨z, ?_⟩
  rw [← hmatrix]
  change ((zsqrtdToComplex d).mapMatrix M).det = _
  rw [← RingHom.map_det]
  change M.det = _ at hz
  rw [hz, map_mul, map_pow, map_natCast]

/-- Log determinant identity under arbitrary nonzero complex row and column scalings. -/
theorem scale_log_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (r c : ι → ℂ)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ i, c i ≠ 0) (hdet : V.det ≠ 0) :
    Real.log ‖(Matrix.of fun i j => r i * (c j * V i j)).det‖ =
      (∑ i, Real.log ‖r i‖) + (∑ i, Real.log ‖c i‖) + Real.log ‖V.det‖ := by
  have hrm : ∏ i, ‖r i‖ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr (hr i)
  have hcm : ∏ i, ‖c i‖ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr (hc i)
  have hdm : ‖V.det‖ ≠ 0 := norm_ne_zero_iff.mpr hdet
  change Real.log ‖Matrix.det (fun i j => r i * (c j * V i j))‖ = _
  rw [Arithmetic.det_row_column_scale, norm_mul, norm_mul, norm_prod, norm_prod,
    Real.log_mul (mul_ne_zero hrm hcm) hdm, Real.log_mul hrm hcm,
    Real.log_prod fun i _ => norm_ne_zero_iff.mpr (hr i),
    Real.log_prod fun i _ => norm_ne_zero_iff.mpr (hc i)]

/-- Base clearing cost for `B ∈ ℤ[√(-d)] \ {0}`. -/
noncomputable def circularBaseCost {m K : ℕ} {w0 v0 θ H : ℝ}
    (d : ℕ) (B : Zsqrtd (-(d : ℤ))) (q : Fin m → ℕ)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) : ℝ :=
  ∑ σ, (((K - 1) * (selection σ).1 0 : ℕ) : ℝ) * Real.log ‖zsqrtdToComplex d B‖

theorem circularBaseCost_le {m K : ℕ} {w0 v0 θ H : ℝ}
    (d : ℕ) (hd : 1 ≤ d) (B : Zsqrtd (-(d : ℤ))) (hB : B ≠ 0)
    (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    circularBaseCost d B q selection ≤
      (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) *
        H * ((K - 1 : ℕ) : ℝ) * Real.log ‖zsqrtdToComplex d B‖ / w0 := by
  have hlog : 0 ≤ Real.log ‖zsqrtdToComplex d B‖ :=
    Real.log_nonneg (one_le_norm_zsqrtdToComplex hd hB)
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hcost (σ : Row K v0 θ (logWeights q) H) :
      (((K - 1) * (selection σ).1 0 : ℕ) : ℝ) * Real.log ‖zsqrtdToComplex d B‖ ≤
        H * ((K - 1 : ℕ) : ℝ) * Real.log ‖zsqrtdToComplex d B‖ / w0 := by
    have hb := column_weight_le hw0 hw (selection σ)
    have hs : 0 ≤ ∑ i, logWeights q i * ((selection σ).1 i.succ : ℝ) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
    have hc : ((selection σ).1 0 : ℝ) ≤ H / w0 := by
      apply (le_div_iff₀ hw0).mpr
      nlinarith only [hb, hs]
    have hmult := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg (K - 1)) hlog)
    calc
      _ = ((selection σ).1 0 : ℝ) * (((K - 1 : ℕ) : ℝ) * Real.log ‖zsqrtdToComplex d B‖) := by
        push_cast; ring
      _ ≤ (H / w0) * (((K - 1 : ℕ) : ℝ) * Real.log ‖zsqrtdToComplex d B‖) := hmult
      _ = _ := by ring
  calc
    circularBaseCost d B q selection
        ≤ ∑ _σ : Row K v0 θ (logWeights q) H,
            H * ((K - 1 : ℕ) : ℝ) * Real.log ‖zsqrtdToComplex d B‖ / w0 :=
          Finset.sum_le_sum (fun σ _ => hcost σ)
    _ = _ := by simp; ring

theorem circularSelectedMinor_log_lower_of_supported_budget {m K : ℕ} {w0 v0 θ F H : ℝ}
    (d : ℕ) (hd : 1 ≤ d) (A B : Zsqrtd (-(d : ℤ))) (hB : B ≠ 0)
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (f n q : Fin m → ℕ)
    (hqn : ∀ i, q i = f i * b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (L : ℕ)
    (hL : ∀ g : Row K v0 θ (logWeights q) H → Label K (logWeights q) w0 H,
      Function.Injective g → (∀ ρ, ∀ i, ρ.2.1 i.succ ≤ (g ρ).2.1.1 i) →
      L ≤ ∑ ρ, (labelCost n (g ρ) - rowOffset n ρ))
    (hdet : (circularSelectedMinor d K w0 v0 θ F H A B p q selection).det ≠ 0) :
    (L : ℝ) * Real.log b -
      (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) *
        Real.log (denominator q (truncationOrders q F v0) H) - columnCost q selection -
        circularBaseCost d B q selection +
      rowCost K v0 θ q H ≤
      Real.log ‖(circularSelectedMinor d K w0 v0 θ F H A B p q selection).det‖ := by
  let J := Row K v0 θ (logWeights q) H
  let M := Fintype.card J
  let CM := clearedCircularMatrix (F := F) d A B p q selection
  let D := denominator q (truncationOrders q F v0) H
  let R (ρ : J) := rowScale q (fun i => ρ.2.1 i.succ)
  let C (σ : J) := circularColumnScale d B K ((selection σ).1 0) q (fun i => (selection σ).1 i.succ)
  let V := circularSelectedMinor d K w0 v0 θ F H A B p q selection
  have hqp : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by decide) (hq i)
  have hD : 0 < D := denominator_pos _ _ _
  have hR (i : J) : 0 < R i := rowScale_pos hqp _
  have hBne : zsqrtdToComplex d B ≠ 0 := by rwa [ne_eq, zsqrtdToComplex_eq_zero_iff hd]
  have hBnorm : 0 < ‖zsqrtdToComplex d B‖ := norm_pos_iff.mpr hBne
  have hCne (i : J) : C i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hBne) (by exact_mod_cast (columnScale_pos hqp _).ne')
  have hform : CM = fun i j => ((D * R i : ℝ) : ℂ) * (C j * V i j) := rfl
  have hCMdet : CM.det ≠ 0 := by
    rw [hform, Arithmetic.det_row_column_scale]
    apply mul_ne_zero _ hdet
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (mul_pos hD (hR i)).ne'
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => hCne i
  have hlogR (i : J) : Real.log ‖((D * R i : ℝ) : ℂ)‖ = Real.log D + Real.log (R i) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hD (hR i)),
      Real.log_mul hD.ne' (hR i).ne']
  have hlogC (i : J) : Real.log ‖C i‖ =
      (((K - 1) * (selection i).1 0 : ℕ) : ℝ) * Real.log ‖zsqrtdToComplex d B‖ +
        Real.log (columnScale q (fun k => (selection i).1 k.succ)) := by
    dsimp only [C, circularColumnScale]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (columnScale_pos hqp _),
      Real.log_mul (pow_pos hBnorm _).ne' (columnScale_pos hqp _).ne', Real.log_pow]
  have hlogEq : Real.log ‖CM.det‖ =
      (M : ℝ) * Real.log D - rowCost K v0 θ q H + columnCost q selection +
        circularBaseCost d B q selection + Real.log ‖V.det‖ := by
    have hsc := scale_log_complex V (fun i => ((D * R i : ℝ) : ℂ)) C
      (fun i => by exact_mod_cast (mul_pos hD (hR i)).ne') hCne hdet
    change Real.log ‖CM.det‖ = _ at hsc
    rw [hsc]
    simp_rw [hlogR, hlogC]
    simp only [R, log_rowScale hqp, log_columnScale hqp, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_neg_distrib,
      rowCost, columnCost, circularBaseCost, M, J]
    ring
  obtain ⟨z, hz⟩ := clearedCircular_det_exists_on_support (F := F) d hd A B hB p b f n q
    hqn hq hw0 selection L hL
  change CM.det = (b : ℂ) ^ L * zsqrtdToComplex d z at hz
  have hzn : z ≠ 0 := by
    intro hzero
    rw [hzero, map_zero, mul_zero] at hz
    exact hCMdet hz
  have hbp : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hz1 : (1 : ℝ) ≤ ‖zsqrtdToComplex d z‖ := one_le_norm_zsqrtdToComplex hd hzn
  have hnormz : (0 : ℝ) < ‖zsqrtdToComplex d z‖ := lt_of_lt_of_le zero_lt_one hz1
  have hpow : (L : ℝ) * Real.log b ≤ Real.log ‖CM.det‖ := by
    rw [hz, norm_mul, norm_pow, Complex.norm_natCast, Real.log_mul
      (pow_pos hbp _).ne' hnormz.ne', Real.log_pow]
    linarith [Real.log_nonneg hz1]
  rw [hlogEq] at hpow
  change (L : ℝ) * _ - (M : ℝ) * _ - _ - _ + rowCost K v0 θ q H ≤ _
  linarith

/-! ## Cheap-label counting and normalized lower bound -/

noncomputable def cheap {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H T : ℝ) :
    Finset (Label K w w0 H) :=
  Finset.univ.filter (fun t => t.2.1.1 ∈ labels w T)

theorem cheap_card {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H T : ℝ) :
    (cheap K w w0 H T).card ≤ K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex w T).card := by
  classical
  let s : Finset (Fin K × (Fin m → ℕ) × Fin (⌊H / w0⌋₊ + 1)) :=
    Finset.univ ×ˢ (realWeightedSimplex w T ×ˢ Finset.univ)
  have hcard : (cheap K w w0 H T).card ≤ s.card := by
    apply Finset.card_le_card_of_injOn
      (fun t => (t.1, Finsupp.equivFunOnFinite t.2.1.1, t.2.2))
    · intro t ht
      have hmem := (Finset.mem_filter.mp ht).2
      rw [labels, Finset.mem_map] at hmem
      obtain ⟨v, hv, hveq⟩ := hmem
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
      simpa [← hveq] using hv
    · intro t1 _ t2 _ heq
      dsimp only at heq
      have h1 : t1.1 = t2.1 := (Prod.mk.inj heq).1
      have h23 := Prod.mk.inj (Prod.mk.inj heq).2
      have h2 : t1.2.1.1 = t2.2.1.1 := Finsupp.equivFunOnFinite.injective h23.1
      have h3 : t1.2.2 = t2.2.2 := h23.2
      exact Prod.ext h1 (Prod.ext (Subtype.ext h2) h3)
  refine hcard.trans_eq ?_
  simp [s, Finset.card_product, Fintype.card_fin]
  ring

private theorem supported_row_budget {m K : ℕ} {v0 θ w0 H wmin U : ℝ}
    (b : ℕ) (n q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hv0 : 0 < v0) (hθ : 0 < θ) (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (hU : 0 ≤ U) (hU1 : U ≤ 1)
    (hshare : ∀ i, U * Real.log (q i) ≤ (n i : ℝ) * Real.log b)
    (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H)
    (hs : ∀ i, ρ.2.1 i.succ ≤ t.2.1.1 i) :
    U * (∑ i, (t.2.1.1 i : ℝ) * logWeights q i) +
      (1 - U) * (∑ i, (ρ.2.1 i.succ : ℝ) * logWeights q i) - (θ + U) * (H / wmin) ≤
    ((labelCost n t - rowOffset n ρ : ℕ) : ℝ) * Real.log b +
      ∑ i, (ρ.2.1 i.succ : ℝ) * Real.log (q i) := by
  let a := t.2.1.1
  let β (i : Fin m) := ρ.2.1 i.succ
  have ha : (∑ i, (a i : ℝ) * logWeights q i) ≤ H := by
    simpa [mul_comm, logWeights] using
      (mem_labels _ (fun i => ceil_log_weight_pos (hq i)) H a).mp t.2.1.2
  have hβ : (∑ i, (β i : ℝ) * logWeights q i) ≤ H * θ :=
    row_weighted_cost_le hv0 hθ (fun i => ceil_log_weight_pos (hq i)) ρ
  have hloga := Arithmetic.row_log_cost_lower Finset.univ a q wmin H hmin (fun i _ => hwm i) ha
  have hlogβ := Arithmetic.row_log_cost_lower Finset.univ β q wmin (H * θ) hmin (fun i _ => hwm i) hβ
  have hsub : rowOffset n ρ ≤ labelCost n t := by
    unfold rowOffset labelCost cost
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hs i))
  have hcost : ((labelCost n t - rowOffset n ρ : ℕ) : ℝ) * Real.log b =
      ∑ i, ((a i : ℝ) - β i) * ((n i : ℝ) * Real.log b) := by
    rw [Nat.cast_sub hsub]
    unfold labelCost rowOffset cost
    simp only [Nat.cast_sum, Nat.cast_mul, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> dsimp [a, β] <;> ring
  have hweighted := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ =>
    mul_le_mul_of_nonneg_left (hshare i) (sub_nonneg.mpr
      (by exact_mod_cast hs i : (β i : ℝ) ≤ a i)))
  have hleft : (∑ i, ((a i : ℝ) - β i) * (U * Real.log (q i))) =
      U * ((∑ i, (a i : ℝ) * Real.log (q i)) -
        ∑ i, (β i : ℝ) * Real.log (q i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hleft, ← hcost] at hweighted
  have h1 := mul_le_mul_of_nonneg_left hloga hU
  have h2 := mul_le_mul_of_nonneg_left hlogβ (sub_nonneg.mpr hU1)
  change U * (∑ i, (a i : ℝ) * logWeights q i) +
      (1 - U) * (∑ i, (β i : ℝ) * logWeights q i) - (θ + U) * (H / wmin) ≤
    _ + ∑ i, (β i : ℝ) * Real.log (q i)
  simp only [logWeights]
  have he : 0 ≤ U * θ * (H / wmin) :=
    mul_nonneg (mul_nonneg hU hθ.le)
      (div_nonneg (le_trans (Finset.sum_nonneg (fun i _ =>
        mul_nonneg (Nat.cast_nonneg (a i)) (ceil_log_weight_pos (hq i)).le)) ha) hmin.le)
  rw [mul_comm H θ, mul_div_assoc] at h2
  ring_nf at hweighted h1 h2 he ⊢
  linarith only [hweighted, h1, h2, he]

private theorem real_label_budget {I J : Type*} [Fintype I] [Fintype J]
    (g : I → J) (hg : Function.Injective g) (bad : Finset J) (weight : J → ℝ)
    (η T : ℝ) (hT : 0 ≤ T) (hbad : (bad.card : ℝ) ≤ η * Fintype.card I)
    (hw : ∀ j, 0 ≤ weight j) (hgood : ∀ j ∉ bad, T ≤ weight j) :
    (1 - η) * Fintype.card I * T ≤ ∑ i, weight (g i) := by
  classical
  let good := Finset.univ.filter (fun i : I => g i ∉ bad)
  let low := Finset.univ.filter (fun i : I => g i ∈ bad)
  have hl : low.card ≤ bad.card := Finset.card_le_card_of_injOn g
    (fun _ hi => (Finset.mem_filter.mp hi).2) hg.injOn
  have hcard : good.card + low.card = Fintype.card I := by
    simpa [good, low, add_comm] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I)) (fun i => g i ∈ bad))
  have hcardR : (good.card : ℝ) + (low.card : ℝ) = Fintype.card I := by exact_mod_cast hcard
  have hlR : (low.card : ℝ) ≤ bad.card := by exact_mod_cast hl
  calc
    _ ≤ (good.card : ℝ) * T := mul_le_mul_of_nonneg_right (by linarith) hT
    _ = ∑ _ ∈ good, T := by simp
    _ ≤ ∑ i ∈ good, weight (g i) :=
      Finset.sum_le_sum (fun i hi => hgood (g i) (Finset.mem_filter.mp hi).2)
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => hw _)

/-- **Normalized partly smooth arithmetic lower bound over `ℤ[√(-d)]`**, retaining
`(1 - U) * meanRowWeight` with zero Galois-conjugate loss. -/
theorem normalized_lower_circular {m K : ℕ} {w0 v0 θ F H wmin A_param η U : ℝ}
    (d : ℕ) (hd : 1 ≤ d) (A B : Zsqrtd (-(d : ℤ))) (hB : B ≠ 0)
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (f n q : Fin m → ℕ)
    (hqn : ∀ i, q i = f i * b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H)
    (hF : 0 ≤ F) (hA : 0 ≤ A_param) (hmin : 0 < wmin)
    (hwm : ∀ i, wmin ≤ logWeights q i)
    (hU : 0 ≤ U) (hU1 : U ≤ 1)
    (hshare : ∀ i, U * Real.log (q i) ≤ (n i : ℝ) * Real.log b)
    (hcount : ((K * (⌊H / w0⌋₊ + 1) *
        (realWeightedSimplex (logWeights q) (A_param * H)).card : ℕ) : ℝ) ≤
      η * (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ))
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (hdet : (circularSelectedMinor d K w0 v0 θ F H A B p q selection).det ≠ 0) :
    -1 + U * ((1 - η) * A_param) + (1 - U) * meanRowWeight K v0 θ q H -
      (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i + (θ + U) / wmin +
        ((K - 1 : ℕ) : ℝ) * Real.log ‖zsqrtdToComplex d B‖ / w0) ≤
      Real.log ‖(circularSelectedMinor d K w0 v0 θ F H A B p q selection).det‖ /
        ((Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * H) := by
  classical
  let I := Row K v0 θ (logWeights q) H
  let R := Fintype.card I
  let J := Label K (logWeights q) w0 H
  let Bd := cheap K (logWeights q) w0 H (A_param * H)
  let D := denominator q (truncationOrders q F v0) H
  let E := Arithmetic.lcmConstant * F * m / v0 +
    Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i
  let db := ((K - 1 : ℕ) : ℝ) * Real.log ‖zsqrtdToComplex d B‖ / w0
  let iw := (θ + U) / wmin
  let Bval := U * ((1 - η) * (R : ℝ) * (A_param * H)) +
    (1 - U) * rowWeightedSum K v0 θ q H - (R : ℝ) * H * iw
  let L := ⌈(Bval - rowCost K v0 θ q H) / Real.log (b : ℝ)⌉₊
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast actual_row_card_pos hK hv0 hθ hH hw
  have hBd : (Bd.card : ℝ) ≤ η * R :=
    (by exact_mod_cast cheap_card K (logWeights q) w0 H (A_param * H) :
      (Bd.card : ℝ) ≤ ((K * (⌊H / w0⌋₊ + 1) *
        (realWeightedSimplex (logWeights q) (A_param * H)).card : ℕ) : ℝ)).trans hcount
  have hbLog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hL (g : I → J) (hg : Function.Injective g)
      (hs : ∀ ρ i, ρ.2.1 i.succ ≤ (g ρ).2.1.1 i) :
      L ≤ ∑ ρ, (labelCost n (g ρ) - rowOffset n ρ) := by
    let wt (t : J) := ∑ i, (t.2.1.1 i : ℝ) * logWeights q i
    have hlarge (t : J) (ht : t ∉ Bd) : A_param * H ≤ wt t := by
      by_contra! h
      apply ht
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, (mem_labels _ hw _ _).mpr ?_⟩
      simpa [wt, mul_comm] using h.le
    have hbudget := real_label_budget g hg Bd wt η (A_param * H) (mul_nonneg hA hH.le) hBd
      (fun _ => Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i).le)) hlarge
    have hbudgetU := mul_le_mul_of_nonneg_left hbudget hU
    have hrows := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun ρ _ =>
      supported_row_budget b n q hq hv0 hθ hmin hwm hU hU1 hshare ρ (g ρ) (hs ρ))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hrows
    change U * (∑ ρ, wt (g ρ)) + (1 - U) * rowWeightedSum K v0 θ q H -
      (θ + U) * ((R : ℝ) * (H / wmin)) ≤
      (∑ ρ : I, ((labelCost n (g ρ) - rowOffset n ρ : ℕ) : ℝ)) * Real.log b + rowCost K v0 θ q H at hrows
    dsimp only [L]
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hbLog).mpr
    rw [Nat.cast_sum]
    dsimp only [Bval, iw]
    change U * ((1 - η) * (R : ℝ) * (A_param * H)) ≤ _ at hbudgetU
    ring_nf at hrows hbudgetU ⊢
    linarith only [hrows, hbudgetU]
  have he := circularSelectedMinor_log_lower_of_supported_budget (F := F)
    d hd A B hB p b hb f n q hqn hq hw0 selection L hL hdet
  have hDecimal : Bval - rowCost K v0 θ q H ≤ (L : ℝ) * Real.log b :=
    (div_le_iff₀ hbLog).mp (Nat.le_ceil _)
  have hD : Real.log D ≤ H * E := log_denominator_le F v0 H hF hv0 hH hw
  have hDX := mul_le_mul_of_nonneg_left hD hRpos.le
  have hC := selected_column_log_cost_le q hq hw0 selection
  have hbase := circularBaseCost_le d hd B hB q hq hw0 selection
  have hbase' : circularBaseCost d B q selection ≤ (R : ℝ) * H * db := by
    refine hbase.trans (le_of_eq ?_)
    dsimp only [db, R, I]
    ring
  change (L : ℝ) * Real.log b - (R : ℝ) * Real.log D - columnCost q selection -
    circularBaseCost d B q selection + rowCost K v0 θ q H ≤ _ at he
  change columnCost q selection ≤ (R : ℝ) * H at hC
  have hRH := mul_pos hRpos hH
  apply (le_div_iff₀ hRH).mpr
  change (-1 + U * ((1 - η) * A_param) + (1 - U) *
    (rowWeightedSum K v0 θ q H / ((R : ℝ) * H)) - (E + iw + db)) * ((R : ℝ) * H) ≤ _
  have hcancel : (rowWeightedSum K v0 θ q H / ((R : ℝ) * H)) * ((R : ℝ) * H) =
      rowWeightedSum K v0 θ q H := div_mul_cancel₀ _ hRH.ne'
  have hgoal : Bval - (R : ℝ) * H - (R : ℝ) * H * E - (R : ℝ) * H * db ≤
      Real.log ‖(circularSelectedMinor d K w0 v0 θ F H A B p q selection).det‖ := by
    linarith only [he, hDecimal, hDX, hC, hbase']
  convert hgoal using 1
  rw [sub_mul, add_mul, add_mul, mul_assoc (1 - U), hcancel]
  dsimp only [Bval]
  ring

end ArctanPartlySmooth
