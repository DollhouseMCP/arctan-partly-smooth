-- Adapted from MuBLog/Arith/Rows.lean & MuBLog/PartlySmooth/Rows.lean (Apache-2.0)
-- and YinkaiYu/pi-base-b-irrationality-exponent (Apache-2.0), generalized to `ℤ[√(-d)]`.
import RationalLogArithmeticAssembly
import ArctanPartlySmooth.ZsqrtdRing
import Mathlib.Tactic.LinearCombination

/-!
# Partly smooth row expansion of the circular-logarithm selected minor over `ℤ[√(-d)]`

For any integer `d ≥ 1` and nonzero `A, B ∈ ℤ[√(-d)]`, clears the selected minor at
multiplicative centres `(φ A / φ B)^j` and additive centres `(2 √(-d)) * (p_i / q_i)`
into `ℤ[√(-d)]` (`Zsqrtd (-(d : ℤ))`), extracting the common base powers `b^(cost n a - cost n β)`
while absorbing cofactors `c_i^(a_i - β_i)` into the row scalar and `rFactor` into the label vector.
-/

set_option autoImplicit false

open scoped BigOperators
open OAI.PiExponent

namespace ArctanPartlySmooth

open InterpolationMatrix MatrixArithmetic

/-! ## Taylor denominator integrality over `ℤ` (hence over `ℤ[√(-d)]`) -/

theorem cleared_log_integral (T : ℕ) :
    Polynomial.C (Nat.lcmUpto T : ℂ) * PowerSeries.trunc T (PowerSeries.log ℂ) ∈
      (Polynomial.mapRingHom (Int.castRingHom ℂ)).range := by
  apply (Polynomial.mem_map_range _).mpr
  intro k
  rw [Polynomial.coeff_C_mul, PowerSeries.coeff_trunc]
  split_ifs with hk
  · by_cases hzero : k = 0
    · simp [hzero]
    obtain ⟨u, hu⟩ := Arithmetic.dvd_lcmUpto_of_pos_le (Nat.pos_of_ne_zero hzero)
      (show k ≤ T by omega)
    refine ⟨((-1 : ℤ) ^ (k + 1)) * (u : ℤ), ?_⟩
    rw [PowerSeries.coeff_log, ite_eq_right hzero, hu]
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hzero
    push_cast
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
    field_simp
  · simp

theorem product_coeff_integral {m : ℕ} (T e d : Fin m → ℕ)
    (hd : ∀ i, d i ≤ e i) (k : ℕ) :
    (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) *
      (∏ i, PowerSeries.trunc (T i) (PowerSeries.log ℂ) ^ d i).coeff k ∈
      (Int.castRingHom ℂ).range := by
  let φ := Int.castRingHom ℂ
  let S := (Polynomial.mapRingHom φ).range
  let L (i : Fin m) := Nat.lcmUpto (T i)
  let f (i : Fin m) := PowerSeries.trunc (T i) (PowerSeries.log ℂ)
  have hi (i : Fin m) : Polynomial.C ((L i : ℂ) ^ e i) * f i ^ d i ∈ S := by
    have hL : Polynomial.C (L i : ℂ) ∈ S := ⟨Polynomial.C (L i : ℤ), by simp [φ]⟩
    have h := S.mul_mem (S.pow_mem hL (e i - d i)) (S.pow_mem (cleared_log_integral (T i)) (d i))
    change Polynomial.C ((L i : ℂ) ^ e i) * f i ^ d i ∈ S
    rw [show e i = (e i - d i) + d i from (Nat.sub_add_cancel (hd i)).symm, pow_add]
    simpa only [map_mul, map_pow, mul_pow, mul_assoc, L, f] using h
  have hprod := S.prod_mem (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [Finset.prod_mul_distrib, ← map_prod] at hprod
  exact (by simpa only [Polynomial.coeff_C_mul] using
    (Polynomial.mem_map_range φ).mp hprod k)

theorem mem_zsqrtdToComplex_range_of_int {d : ℕ} {z : ℂ}
    (hz : z ∈ (Int.castRingHom ℂ).range) : z ∈ (zsqrtdToComplex d).range := by
  obtain ⟨k, rfl⟩ := hz
  exact ⟨(k : Zsqrtd (-(d : ℤ))), by simp⟩

/-! ## Entry scaling and binomial shift expansion -/

theorem scale_entry {m : ℕ} (q r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (hq : ∀ i, q i ≠ 0)
    (j s h : ℕ) (β α : Fin m → ℕ) :
    ((∏ i, q i ^ α i) / (∏ i, q i ^ β i)) * entry r G j s β h α =
      entry (fun i => q i * r i) (fun i => Polynomial.C (q i) * G i) j s β h α := by
  classical
  by_cases hβα : ∀ i, β i ≤ α i
  · have hratio : (∏ i, q i ^ α i) / (∏ i, q i ^ β i) =
        ∏ i, q i ^ (α i - β i) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [div_eq_mul_inv] using (pow_sub₀ (q i) (hq i) (hβα i)).symm
    have hm := scalar_product_mul_coeff q (fun i => α i - β i)
      ((1 + Polynomial.X) ^ h)
      (fun i => Polynomial.C ((j : ℂ) * r i) + G i) s
    have hp (i : Fin m) : Polynomial.C (q i) *
        (Polynomial.C ((j : ℂ) * r i) + G i) =
        Polynomial.C ((j : ℂ) * (q i * r i)) + Polynomial.C (q i) * G i := by
      rw [mul_add, ← map_mul]
      congr 2
      ring
    simp_rw [hp] at hm
    rw [hratio, entry_eq_binomial_product, entry_eq_binomial_product,
      mul_left_comm, hm]
  · rw [entry_eq_zero_of_not_le _ _ _ _ _ _ _ hβα,
      entry_eq_zero_of_not_le _ _ _ _ _ _ _ hβα, mul_zero]

theorem support_shift_subset {m : ℕ} (z : Fin m → ℂ) (α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    (RowTranslation.shift (fun i => Polynomial.C (z i))
      (MvPolynomial.monomial (exponentVector α) (1 : Polynomial ℂ))).support ⊆ S := by
  classical
  intro a ha
  apply hS
  intro i
  by_contra! h
  apply MvPolynomial.mem_support_iff.mp ha
  change RowTranslation.shiftCoefficient _ a (exponentVector α) = _
  rw [RowTranslation.shiftCoefficient_eq]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Nat.choose_eq_zero_of_lt h]

noncomputable def centerFactor {m : ℕ} (z : Fin m → ℂ)
    (a : Fin m →₀ ℕ) (α : Fin m → ℕ) : ℂ :=
  ∏ i, ((α i).choose (a i) : ℂ) * z i ^ (α i - a i)

theorem shift_split {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (β α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    RowTranslation.shiftCoefficient
      (fun i => Polynomial.C (z i) + Polynomial.C (q i) * G i)
      (exponentVector β) (exponentVector α) =
    ∑ a ∈ S, Polynomial.C (centerFactor z a α *
          (∏ i, ((a i).choose (β i) : ℂ)) * ∏ i, q i ^ (a i - β i)) *
        ∏ i, G i ^ (a i - β i) := by
  classical
  let p := RowTranslation.shift (fun i => Polynomial.C (z i))
    (MvPolynomial.monomial (exponentVector α) (1 : Polynomial ℂ))
  have hcc (a : Fin m →₀ ℕ) : p.coeff a = Polynomial.C (centerFactor z a α) := by
    change RowTranslation.shiftCoefficient _ a (exponentVector α) = _
    rw [RowTranslation.shiftCoefficient_eq]
    simp [centerFactor]
  have hsplit : RowTranslation.shiftCoefficient
        (fun i => Polynomial.C (z i) + Polynomial.C (q i) * G i)
        (exponentVector β) (exponentVector α) =
      (RowTranslation.shift (fun i => Polynomial.C (q i) * G i) p).coeff
        (exponentVector β) := by
    simp only [p, RowTranslation.shift_add, RowTranslation.shiftCoefficient, add_comm]
  rw [hsplit, RowTranslation.coeff_shift_over _ _ _ S (support_shift_subset z α S hS)]
  apply Finset.sum_congr rfl
  intro a _
  rw [hcc, RowTranslation.shiftCoefficient_eq]
  simp only [exponentVector_apply, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod,
    map_pow, map_natCast]
  ring

theorem entry_expansion {m : ℕ} (r q : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (j s h : ℕ) (β α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    entry r (fun i => Polynomial.C (q i) * G i) j s β h α =
      ∑ a ∈ S, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal s,
        ((∏ i, ((a i).choose (β i) : ℂ)) * (∏ i, q i ^ (a i - β i)) *
          (∏ i, G i ^ (a i - β i)).coeff kl.2) *
        ((h.choose kl.1 : ℂ) * centerFactor (fun i => (j : ℂ) * r i) a α) := by
  classical
  have hm : (monomialImage r (fun i => Polynomial.C (q i) * G i) j h α).coeff
      (exponentVector β) = (1 + Polynomial.X) ^ h *
        RowTranslation.shiftCoefficient
          (fun i => Polynomial.C ((j : ℂ) * r i) + Polynomial.C (q i) * G i)
          (exponentVector β) (exponentVector α) := by
    rw [monomialImage, MvPolynomial.coeff_C_mul, RowTranslation.shiftCoefficient,
      RowTranslation.shift_monomial_one]
    simp only [exponentVector_apply, add_comm]
  rw [entry, hm, shift_split _ q G β α S hS, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro kl _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow]
  ring

theorem fixed_labels (s L : ℕ) (f : ℕ → ℕ → ℂ)
    (hz : ∀ l k, L < l → f l k = 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, f p.1 p.2) =
      ∑ l ∈ Finset.range (L + 1), if l ≤ s then f l (s - l) else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  by_cases h : s ≤ L
  · calc
      _ = ∑ l ∈ Finset.range (s + 1), if l ≤ s then f l (s - l) else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        simp only [Finset.mem_range] at hl
        simp [show l ≤ s by omega]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro l _ hl
        simp only [Finset.mem_range] at hl
        simp [show ¬ l ≤ s by omega]
  · calc
      _ = ∑ l ∈ Finset.range (L + 1), f l (s - l) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro l _ hl
        simp only [Finset.mem_range] at hl
        exact hz _ _ (by omega)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l hl
        simp only [Finset.mem_range] at hl
        simp [show l ≤ s by omega]

def cost {m : ℕ} (n : Fin m → ℕ) (a : Fin m → ℕ) : ℕ := ∑ i, n i * a i

theorem extract_base {m : ℕ} (b : ℕ) (n β : Fin m → ℕ) (a : Fin m →₀ ℕ) :
    (∏ i, ((a i).choose (β i) : ℂ)) *
        (∏ i, ((b : ℂ) ^ n i) ^ (a i - β i)) =
      (∏ i, ((a i).choose (β i) : ℂ)) * (b : ℂ) ^ (cost n a - cost n β) := by
  classical
  by_cases hb : ∀ i, β i ≤ a i
  · congr 1
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    have h : (∑ i, n i * (a i - β i)) + cost n β = cost n a := by
      unfold cost
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Nat.mul_add, Nat.sub_add_cancel (hb i)]
    omega
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have hz : (∏ i, ((a i).choose (β i) : ℂ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Nat.choose_eq_zero_of_lt hi]
    simp [hz]

noncomputable def cofactor {m : ℕ} (c β : Fin m → ℕ) (a : Fin m →₀ ℕ) : ℂ :=
  ∏ i, (c i : ℂ) ^ (a i - β i)

theorem cofactor_integer {m : ℕ} (c β : Fin m → ℕ) (a : Fin m →₀ ℕ) :
    cofactor c β a ∈ (Int.castRingHom ℂ).range :=
  ⟨∏ i, (c i : ℤ) ^ (a i - β i), by simp [cofactor]⟩

noncomputable def clearedScalar {m : ℕ} (T e β : Fin m → ℕ) (s : ℕ)
    (a : Fin m →₀ ℕ) (l : ℕ) : ℂ :=
  if l ≤ s then
    (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) * (∏ i, ((a i).choose (β i) : ℂ)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff (s - l)
  else 0

theorem clearedScalar_integer {m : ℕ} (T e β : Fin m → ℕ) (s : ℕ)
    (a : Fin m →₀ ℕ) (l : ℕ) (hdeg : ∀ i, a i - β i ≤ e i) :
    clearedScalar T e β s a l ∈ (Int.castRingHom ℂ).range := by
  unfold clearedScalar
  split
  · have h := product_coeff_integral T e (fun i => a i - β i) hdeg (s - l)
    have hc : (∏ i, ((a i).choose (β i) : ℂ)) ∈ (Int.castRingHom ℂ).range :=
      ⟨∏ i, ((a i).choose (β i) : ℤ), by simp⟩
    convert (Int.castRingHom ℂ).range.mul_mem h hc using 1
    unfold truncatedLog
    ring
  · exact (Int.castRingHom ℂ).range.zero_mem

noncomputable def vectorCoordinate {m : ℕ} (z : Fin m → ℂ)
    (j : ℕ) (a : Fin m →₀ ℕ) (l h : ℕ) (α : Fin m → ℕ) : ℂ :=
  (h.choose l : ℂ) * centerFactor (fun i => (j : ℂ) * z i) a α

theorem vectorCoordinate_zsqrtd {m : ℕ} (d : ℕ) (z : Fin m → Zsqrtd (-(d : ℤ)))
    (j : ℕ) (a : Fin m →₀ ℕ) (l h : ℕ) (α : Fin m → ℕ) :
    vectorCoordinate (fun i => zsqrtdToComplex d (z i)) j a l h α ∈
      (zsqrtdToComplex d).range := by
  classical
  unfold vectorCoordinate centerFactor
  refine ⟨((h.choose l : ℕ) : Zsqrtd (-(d : ℤ))) *
      ∏ i, (((α i).choose (a i) : ℕ) : Zsqrtd (-(d : ℤ))) *
        ((j : Zsqrtd (-(d : ℤ))) * z i) ^ (α i - a i), ?_⟩
  simp

theorem cleared_entry_expansion_partly_smooth {m : ℕ} (b : ℕ) (c n q : Fin m → ℕ)
    (hqn : ∀ i, q i = c i * b ^ n i) (hq : ∀ i, q i ≠ 0) (z : Fin m → ℂ)
    (T e β α : Fin m → ℕ) (j s h L : ℕ) (hh : h ≤ L)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) *
      ((∏ i, (q i : ℂ) ^ α i) / (∏ i, (q i : ℂ) ^ β i)) *
      entry (fun i => z i / (q i : ℂ)) (fun i => truncatedLog (T i)) j s β h α =
    ∑ a ∈ S, ∑ l ∈ Finset.range (L + 1),
      ((b : ℂ) ^ (cost n a - cost n β) * (cofactor c β a * clearedScalar T e β s a l)) *
        vectorCoordinate z j a l h α := by
  classical
  have hqC (i : Fin m) : (q i : ℂ) ≠ 0 := by exact_mod_cast hq i
  have hqb (i : Fin m) : (q i : ℂ) = (c i : ℂ) * (b : ℂ) ^ n i := by
    rw [hqn i, Nat.cast_mul, Nat.cast_pow]
  rw [mul_assoc, scale_entry _ _ _ hqC]
  have hcenter (i : Fin m) : (q i : ℂ) * (z i / (q i : ℂ)) = z i := by
    field_simp [hqC i]
  simp_rw [hcenter]
  rw [entry_expansion _ _ _ _ _ _ _ _ S hS, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [fixed_labels s L (fun l k =>
    ((∏ i, ((a i).choose (β i) : ℂ)) * (∏ i, (q i : ℂ) ^ (a i - β i)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff k) *
        ((h.choose l : ℂ) * centerFactor (fun i => (j : ℂ) * z i) a α))]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold clearedScalar vectorCoordinate
    split
    · simp only [hqb, mul_pow, Finset.prod_mul_distrib]
      have hb := extract_base b n β a
      unfold cofactor
      linear_combination
        ((∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) *
          (∏ i, (c i : ℂ) ^ (a i - β i)) *
          (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff (s - l) *
          ((h.choose l : ℂ) * centerFactor (fun i => (j : ℂ) * z i) a α)) * hb
    · simp
  · intro l k hl
    simp [Nat.choose_eq_zero_of_lt (show h < l by omega)]

/-! ## Label simplex and the `ℤ[√(-d)]` circular-logarithm selected minor -/

noncomputable def labels {m : ℕ} (w : Fin m → ℝ) (H : ℝ) : Finset (Fin m →₀ ℕ) :=
  (realWeightedSimplex w H).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_labels {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (H : ℝ) (a : Fin m →₀ ℕ) :
    a ∈ labels w H ↔ ∑ i, w i * (a i : ℝ) ≤ H := by
  classical
  rw [labels, Finset.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_realWeightedSimplex hw).mp hv
  · intro h
    exact ⟨Finsupp.equivFunOnFinite a, (mem_realWeightedSimplex hw).mpr h,
      Finsupp.equivFunOnFinite.symm_apply_apply a⟩

theorem labels_column {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (c : Column w0 w H)
    (a : Fin m →₀ ℕ) (ha : ∀ i, a i ≤ c.1 i.succ) : a ∈ labels w H := by
  apply (mem_labels w hw H a).mpr
  have hs : (∑ i, w i * (a i : ℝ)) ≤ ∑ i, w i * (c.1 i.succ : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha i) (hw i).le
  have hh := column_weight_le hw0 hw c
  have h0 : 0 ≤ w0 * (c.1 0 : ℝ) := mul_nonneg hw0.le (Nat.cast_nonneg _)
  linarith

theorem label_degree {m : ℕ} {H : ℝ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {a : Fin m →₀ ℕ} (ha : a ∈ labels w H) (i : Fin m) :
    a i ≤ ⌊H / w i⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ (hw i)).mpr
  rw [mul_comm]
  exact (Finset.single_le_sum (f := fun j => w j * (a j : ℝ))
    (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)).trans
      ((mem_labels w hw H a).mp ha)

theorem column_horizontal_degree {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (c : Column w0 w H) :
    c.1 0 ≤ ⌊H / w0⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ hw0).mpr
  have hs : (0 : ℝ) ≤ ∑ i, w i * (c.1 i.succ : ℝ) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
  have hh := column_weight_le hw0 hw c
  linarith

/-- The `ℤ[√(-d)]` multiplicative-centre clearing factor `A^(j h) * B^((K-1-j) h)`. -/
noncomputable def zsqrtdRFactor (d : ℕ) (A B : Zsqrtd (-(d : ℤ))) (K j h : ℕ) : ℂ :=
  (zsqrtdToComplex d A) ^ (j * h) * (zsqrtdToComplex d B) ^ ((K - 1 - j) * h)

theorem zsqrtdRFactor_mem (d : ℕ) (A B : Zsqrtd (-(d : ℤ))) (K j h : ℕ) :
    zsqrtdRFactor d A B K j h ∈ (zsqrtdToComplex d).range :=
  ⟨A ^ (j * h) * B ^ ((K - 1 - j) * h), by simp [zsqrtdRFactor]⟩

/-- The actual circular-logarithm selected minor at multiplicative centres `(φ A / φ B)^j`
and additive centres `(2 √(-d)) * (p_i / q_i)`. -/
noncomputable def circularSelectedMinor {m : ℕ} (d : ℕ) (K : ℕ) (w0 v0 θ F H : ℝ)
    (A B : Zsqrtd (-(d : ℤ))) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    Matrix (Row K v0 θ (logWeights q) H) (Row K v0 θ (logWeights q) H) ℂ :=
  fun ρ σ =>
    IrrationalityReview.OAIFormalLogAdapter.centeredEntry
      ((zsqrtdToComplex d A / zsqrtdToComplex d B) ^ ρ.1.val)
      (fun i => zsqrtdToComplex d (zsqrtdScale d) * (p i : ℂ) / (q i : ℂ))
      (fun i => truncatedLog (truncationOrders q F v0 i))
      ρ.1.val (ρ.2.1 0) (fun i => ρ.2.1 i.succ)
      ((selection σ).1 0) (fun i => (selection σ).1 i.succ)

/-- The complex column scale `(φ B)^((K - 1) h) * ∏ q_i^{α_i}`. -/
noncomputable def circularColumnScale {m : ℕ} (d : ℕ) (B : Zsqrtd (-(d : ℤ))) (K h : ℕ)
    (q : Fin m → ℕ) (α : Fin m → ℕ) : ℂ :=
  (zsqrtdToComplex d B) ^ ((K - 1) * h) * (columnScale q α : ℂ)

/-- The cleared circular-logarithm minor, whose entries all lie in `ℤ[√(-d)]`. -/
noncomputable def clearedCircularMatrix {m K : ℕ} {w0 v0 θ F H : ℝ}
    (d : ℕ) (A B : Zsqrtd (-(d : ℤ))) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    Matrix (Row K v0 θ (logWeights q) H) (Row K v0 θ (logWeights q) H) ℂ :=
  fun ρ σ =>
    ((denominator q (truncationOrders q F v0) H * rowScale q (fun i => ρ.2.1 i.succ) : ℝ) : ℂ) *
      (circularColumnScale d B K ((selection σ).1 0) q (fun i => (selection σ).1 i.succ) *
        circularSelectedMinor d K w0 v0 θ F H A B p q selection ρ σ)

theorem clearedCircularMatrix_apply {m K : ℕ} {w0 v0 θ F H : ℝ}
    (d : ℕ) (A B : Zsqrtd (-(d : ℤ))) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (ρ σ : Row K v0 θ (logWeights q) H) :
    clearedCircularMatrix (F := F) d A B p q selection ρ σ =
      (∏ i, (Nat.lcmUpto (truncationOrders q F v0 i) : ℂ) ^ ⌊H / logWeights q i⌋₊) *
        ((∏ i, (q i : ℂ) ^ (selection σ).1 i.succ) / (∏ i, (q i : ℂ) ^ ρ.2.1 i.succ)) *
        ((zsqrtdToComplex d B) ^ ((K - 1) * (selection σ).1 0) *
          IrrationalityReview.OAIFormalLogAdapter.centeredEntry
            ((zsqrtdToComplex d A / zsqrtdToComplex d B) ^ ρ.1.val)
            (fun i => (zsqrtdToComplex d (zsqrtdScale d) * (p i : ℂ)) / (q i : ℂ))
            (fun i => truncatedLog (truncationOrders q F v0 i))
            ρ.1.val (ρ.2.1 0) (fun i => ρ.2.1 i.succ)
            ((selection σ).1 0) (fun i => (selection σ).1 i.succ)) := by
  simp only [clearedCircularMatrix, circularSelectedMinor, circularColumnScale,
    denominator, rowScale, columnScale, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_inv]
  ring

theorem zsqrtd_base_column_scale {m : ℕ} (d : ℕ) (hd : 1 ≤ d)
    (A B : Zsqrtd (-(d : ℤ))) (hB : B ≠ 0) (K j s : ℕ) (hj : j < K)
    (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ) (β : Fin m → ℕ) (h : ℕ) (α : Fin m → ℕ) :
    (zsqrtdToComplex d B) ^ ((K - 1) * h) *
      IrrationalityReview.OAIFormalLogAdapter.centeredEntry
        ((zsqrtdToComplex d A / zsqrtdToComplex d B) ^ j) r G j s β h α =
      zsqrtdRFactor d A B K j h * entry r G j s β h α := by
  have hBne : zsqrtdToComplex d B ≠ 0 := by
    rwa [ne_eq, zsqrtdToComplex_eq_zero_iff hd]
  rw [IrrationalityReview.OAIFormalLogAdapter.centeredEntry_eq_original_entry,
    ← pow_mul, ← mul_assoc,
    IrrationalityReview.OAIFormalLogAdapter.rational_base_denominator_identity
      (zsqrtdToComplex d A) (zsqrtdToComplex d B) h j (K - 1) hBne (by omega)]
  rfl

/-- Exact partly smooth expansion of `clearedCircularMatrix` into `b`-powers, integer scalars
(absorbing cofactors), and `ℤ[√(-d)]` label vectors. -/
theorem selectedMinor_expansion_circular {m K : ℕ} {w0 v0 θ F H : ℝ}
    (d : ℕ) (hd : 1 ≤ d) (A B : Zsqrtd (-(d : ℤ))) (hB : B ≠ 0)
    (p : Fin m → ℤ) (b : ℕ) (c n q : Fin m → ℕ)
    (hqn : ∀ i, q i = c i * b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (ρ σ : Row K v0 θ (logWeights q) H) :
    clearedCircularMatrix (F := F) d A B p q selection ρ σ =
    ∑ a ∈ labels (logWeights q) H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1),
      ((b : ℂ) ^ (cost n a - cost n (fun i => ρ.2.1 i.succ)) *
        (cofactor c (fun i => ρ.2.1 i.succ) a *
          clearedScalar (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
            (fun i => ρ.2.1 i.succ) (ρ.2.1 0) a l)) *
        (zsqrtdRFactor d A B K ρ.1.val ((selection σ).1 0) *
          vectorCoordinate (fun i => zsqrtdToComplex d (zsqrtdScale d) * (p i : ℂ))
            ρ.1.val a l ((selection σ).1 0) (fun i => (selection σ).1 i.succ)) := by
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hq0 : ∀ i, q i ≠ 0 := fun i => by have := hq i; omega
  have he := cleared_entry_expansion_partly_smooth b c n q hqn hq0
    (fun i => zsqrtdToComplex d (zsqrtdScale d) * (p i : ℂ))
    (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊) (fun i => ρ.2.1 i.succ)
    (fun i => (selection σ).1 i.succ) ρ.1.val (ρ.2.1 0) ((selection σ).1 0)
    ⌊H / w0⌋₊ (column_horizontal_degree hw0 hw (selection σ))
    (labels (logWeights q) H) (labels_column hw0 hw (selection σ))
  rw [clearedCircularMatrix_apply,
    zsqrtd_base_column_scale d hd A B hB K ρ.1.val (ρ.2.1 0) ρ.1.isLt]
  calc
    _ = zsqrtdRFactor d A B K ρ.1.val ((selection σ).1 0) *
        ((∏ i, (Nat.lcmUpto (truncationOrders q F v0 i) : ℂ) ^ ⌊H / logWeights q i⌋₊) *
          ((∏ i, (q i : ℂ) ^ (selection σ).1 i.succ) / (∏ i, (q i : ℂ) ^ ρ.2.1 i.succ)) *
          entry (fun i => (zsqrtdToComplex d (zsqrtdScale d) * (p i : ℂ)) / (q i : ℂ))
            (fun i => truncatedLog (truncationOrders q F v0 i)) ρ.1.val (ρ.2.1 0)
            (fun i => ρ.2.1 i.succ) ((selection σ).1 0) (fun i => (selection σ).1 i.succ)) := by
      ring
    _ = _ := by
      rw [he, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring

end ArctanPartlySmooth
