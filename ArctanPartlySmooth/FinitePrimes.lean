import Mathlib
import ArctanPartlySmooth.Statements

/-!
# Finite-prime inflation, uniform denominator Ridout (`ε`-net), rational affine transfer,
# and Dirichlet sharpness (`= 1 + δ` for all `0 ≤ δ ≤ 1`)

Purely elementary layer sitting above `FixedBaseLowerBound`:
* `covering`: common exponential scale covering any `S`-smooth integer.
* `finitePrime_of_fixedBase`: finite-prime partly smooth bound from fixed-base bounds.
* `denominatorRidout_of_finitePrime`: the 15-line `ε`-net partition of `[0, 1]` yielding
  `|x - p / q| > s_S(q) * q ^ (-(2 + ε))` uniformly in `q`.
* `finitePrime_of_denominatorRidout`: exact converse (equivalence of the two formulations).
* `finitePrime_affine`, `denominatorRidout_affine`: transfer along `x ↦ u * x + v` (`u ∈ ℚ \ {0}`, `v ∈ ℚ`).
* `fixedBase_sharp`, `fixedBase_sharp_unbounded`, `fixedBaseExponent_eq`, `finitePrimeExponent_eq`:
  exact Dirichlet sharpness `= 1 + δ` for all `0 ≤ δ ≤ 1`.
-/

set_option autoImplicit false

open Filter
open scoped BigOperators

namespace ArctanPartlySmooth

/-! ## Elementary properties of `smoothPart` and `cofactorPart` -/

theorem smoothPart_eq_prod_of_prime {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (q : ℕ) :
    smoothPart S q = ∏ p ∈ S, p ^ q.factorization p := by
  unfold smoothPart
  rw [Finset.filter_true_of_mem hS]

theorem smoothPart_pos (S : Finset ℕ) (q : ℕ) : 0 < smoothPart S q := by
  unfold smoothPart
  exact Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _

theorem smoothPart_dvd (S : Finset ℕ) {q : ℕ} (hq : q ≠ 0) : smoothPart S q ∣ q := by
  have hsplit : smoothPart S q =
      ∏ p ∈ (S.filter Nat.Prime) ∩ q.primeFactors, p ^ q.factorization p := by
    unfold smoothPart
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hnot
    have hnotmem : p ∉ q.primeFactors := fun hqmem => hnot (Finset.mem_inter.mpr ⟨hp, hqmem⟩)
    have hz : q.factorization p = 0 := by
      by_contra hne
      exact hnotmem (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
    simp [hz]
  rw [hsplit]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right

theorem cofactorPart_mul_smoothPart (S : Finset ℕ) {q : ℕ} (hq : q ≠ 0) :
    cofactorPart S q * smoothPart S q = q :=
  Nat.div_mul_cancel (smoothPart_dvd S hq)

theorem cofactorPart_pos (S : Finset ℕ) {q : ℕ} (hq : 0 < q) : 0 < cofactorPart S q := by
  by_contra h
  have h0 : cofactorPart S q = 0 := by omega
  have heq := cofactorPart_mul_smoothPart S hq.ne'
  rw [h0, zero_mul] at heq
  omega

theorem cofactorPart_le_self (S : Finset ℕ) (q : ℕ) : cofactorPart S q ≤ q :=
  Nat.div_le_self q _

theorem smoothPart_le_self (S : Finset ℕ) {q : ℕ} (hq : 0 < q) : smoothPart S q ≤ q :=
  Nat.le_of_dvd hq (smoothPart_dvd S hq.ne')

theorem pow_dvd_smoothPart_of_primeFactors_subset {S : Finset ℕ} {b c n : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hsub : b.primeFactors ⊆ S) :
    b ^ n ∣ smoothPart S (c * b ^ n) := by
  have hbn0 : b ^ n ≠ 0 := (pow_pos hb n).ne'
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hbn0]
  unfold smoothPart
  have hsub' : (b ^ n).primeFactors ⊆ S.filter Nat.Prime := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hp
    · rw [Nat.primeFactors_pow b hn.ne'] at hp
      exact hsub hp
  calc ∏ p ∈ (b ^ n).primeFactors, p ^ (b ^ n).factorization p
      ∣ ∏ p ∈ (b ^ n).primeFactors, p ^ (c * b ^ n).factorization p := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p _
        apply Nat.pow_dvd_pow
        rw [Nat.factorization_mul hc.ne' hbn0]
        simp
    _ ∣ ∏ p ∈ S.filter Nat.Prime, p ^ (c * b ^ n).factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub'

theorem cofactorPart_le_of_mul_pow {S : Finset ℕ} {b c n : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hsub : b.primeFactors ⊆ S) :
    cofactorPart S (c * b ^ n) ≤ c := by
  have hq0 : 0 < c * b ^ n := mul_pos hc (pow_pos hb n)
  have hdvd : b ^ n ∣ smoothPart S (c * b ^ n) :=
    pow_dvd_smoothPart_of_primeFactors_subset hb hc hsub
  have hle : b ^ n ≤ smoothPart S (c * b ^ n) := Nat.le_of_dvd (smoothPart_pos S _) hdvd
  have hmul : cofactorPart S (c * b ^ n) * b ^ n ≤ c * b ^ n := by
    calc cofactorPart S (c * b ^ n) * b ^ n
        ≤ cofactorPart S (c * b ^ n) * smoothPart S (c * b ^ n) :=
          Nat.mul_le_mul_left _ hle
      _ = c * b ^ n := cofactorPart_mul_smoothPart S hq0.ne'
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hb n)

theorem cofactorPart_mul_le (S : Finset ℕ) {M q : ℕ} (hM : 0 < M) (hq : 0 < q) :
    cofactorPart (S ∪ M.primeFactors) (M * q) ≤ cofactorPart S q := by
  have hMq : M * q ≠ 0 := mul_ne_zero hM.ne' hq.ne'
  have hspos : 0 < smoothPart S q := smoothPart_pos S q
  have hMfac : M * smoothPart S q ∣ smoothPart (S ∪ M.primeFactors) (M * q) := by
    have hMs : M * smoothPart S q ≠ 0 := mul_ne_zero hM.ne' hspos.ne'
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hMs]
    unfold smoothPart
    have hsub : (M * smoothPart S q).primeFactors ⊆ (S ∪ M.primeFactors).filter Nat.Prime := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
      rw [Nat.primeFactors_mul hM.ne' hspos.ne'] at hp
      rcases Finset.mem_union.mp hp with hMp | hsp
      · exact Finset.mem_union_right _ hMp
      · have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hsp
        have hdvd : p ∣ ∏ r ∈ S.filter Nat.Prime, r ^ q.factorization r :=
          Nat.dvd_of_mem_primeFactors hsp
        obtain ⟨r, hr, hpr⟩ := (hprime.prime.dvd_finset_prod_iff _).mp hdvd
        have hr' := Finset.mem_filter.mp hr
        have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hprime hr'.2).mp (hprime.dvd_of_dvd_pow hpr)
        subst hpeq
        exact Finset.mem_union_left _ hr'.1
    calc ∏ p ∈ (M * smoothPart S q).primeFactors, p ^ (M * smoothPart S q).factorization p
        ∣ ∏ p ∈ (M * smoothPart S q).primeFactors, p ^ (M * q).factorization p := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p _
          apply Nat.pow_dvd_pow
          rw [Nat.factorization_mul hM.ne' hspos.ne', Nat.factorization_mul hM.ne' hq.ne']
          simp only [Finsupp.coe_add, Pi.add_apply]
          exact Nat.add_le_add_left
            (Nat.factorization_le_iff_dvd hspos.ne' hq.ne' |>.mpr (smoothPart_dvd S hq.ne') p) _
      _ ∣ ∏ p ∈ (S ∪ M.primeFactors).filter Nat.Prime, p ^ (M * q).factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hle : M * smoothPart S q ≤ smoothPart (S ∪ M.primeFactors) (M * q) :=
    Nat.le_of_dvd (smoothPart_pos _ _) hMfac
  have hmul : cofactorPart (S ∪ M.primeFactors) (M * q) * (M * smoothPart S q) ≤
      cofactorPart S q * (M * smoothPart S q) := by
    calc cofactorPart (S ∪ M.primeFactors) (M * q) * (M * smoothPart S q)
        ≤ cofactorPart (S ∪ M.primeFactors) (M * q) * smoothPart (S ∪ M.primeFactors) (M * q) :=
          Nat.mul_le_mul_left _ hle
      _ = M * q := cofactorPart_mul_smoothPart _ hMq
      _ = M * (cofactorPart S q * smoothPart S q) := by rw [cofactorPart_mul_smoothPart S hq.ne']
      _ = cofactorPart S q * (M * smoothPart S q) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (mul_pos hM hspos)

theorem cofactorPart_eq_one_of_primeFactors_subset {S : Finset ℕ} {q : ℕ}
    (hq : 0 < q) (hsub : q.primeFactors ⊆ S) : cofactorPart S q = 1 := by
  have hs : smoothPart S q = q := by
    unfold smoothPart
    have hsub' : q.primeFactors ⊆ S.filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨hsub hp, Nat.prime_of_mem_primeFactors hp⟩
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hq.ne']
    symm
    apply Finset.prod_subset hsub'
    intro p _ hnot
    have hz : q.factorization p = 0 := by
      by_contra hne
      exact hnot (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
    simp [hz]
  unfold cofactorPart
  rw [hs, Nat.div_self hq]

/-! ## Covering lemma and finite-prime inflation -/

/-- A common exponential scale covers a product of arbitrary powers of a finite
set of generators `≥ 2`, at a cost of at most one extra power of each generator. -/
theorem covering {S : Finset ℕ} (ha : ∀ i ∈ S, 2 ≤ i) (e : ℕ → ℕ) {K : ℕ} (hK : 0 < K) :
    let q := ∏ i ∈ S, i ^ e i
    let P := ∏ i ∈ S, i
    let L := ∑ i ∈ S, e i
    let m := L / K + 1
    ∃ B : ℕ, 0 < B ∧ B ≤ P ^ K ∧ q ∣ B ^ m ∧ B ^ m ≤ q * P ^ m ∧ 2 ^ L ≤ q := by
  dsimp only
  let L := ∑ i ∈ S, e i
  let m := L / K + 1
  let f (i : ℕ) := e i / m + 1
  have hm : 0 < m := Nat.succ_pos _
  have hf1 (i : ℕ) : e i ≤ f i * m := by
    simpa only [f, Nat.mul_comm m] using (Nat.lt_mul_div_succ (e i) hm).le
  have hf2 (i : ℕ) : f i * m ≤ e i + m := by
    dsimp [f]
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨∏ i ∈ S, i ^ f i, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_pos (fun i hi => pow_pos (by have := ha i hi; omega) _)
  · rw [← Finset.prod_pow]
    apply Finset.prod_le_prod
    intro i hi
    apply Nat.pow_le_pow_right (by have := ha i hi; omega)
    have he : e i ≤ L := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hlt : e i < K * m := he.trans_lt (Nat.lt_mul_div_succ L hK)
    exact (Nat.div_lt_iff_lt_mul hm).mpr hlt
  · rw [← Finset.prod_pow]
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    rw [← pow_mul]
    exact Nat.pow_dvd_pow _ (hf1 i)
  · rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i hi
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by have := ha i hi; omega) (hf2 i)
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun i hi => Nat.pow_le_pow_left (ha i hi) _)

theorem uniform_fixedBase_lower_bound {x : ℝ}
    (hfb : ∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound x b)
    (R : ℕ) {δ ν : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hν : 1 + δ < ν) :
    ∃ Q : ℕ, ∀ B : ℕ, 2 ≤ B → B ≤ R → ∀ c m : ℕ, 1 ≤ c → Q ≤ c * B ^ m →
      (c : ℝ) ≤ ((c * B ^ m : ℕ) : ℝ) ^ δ → ∀ p : ℤ,
        ((c * B ^ m : ℕ) : ℝ) ^ (-ν) < |x - (p : ℝ) / ((c * B ^ m : ℕ) : ℝ)| := by
  classical
  let Qof : ℕ → ℕ := fun B =>
    if hB : 2 ≤ B then (hfb B hB δ ν hδ0 hδ1 hν).choose else 0
  refine ⟨(Finset.range (R + 1)).sup Qof, fun B hB hBR c m hc hQ hco p => ?_⟩
  have hmem : B ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
  have hle : Qof B ≤ (Finset.range (R + 1)).sup Qof := Finset.le_sup hmem
  have hQB : (hfb B hB δ ν hδ0 hδ1 hν).choose ≤ c * B ^ m := by
    have : Qof B = (hfb B hB δ ν hδ0 hδ1 hν).choose := by simp [Qof, hB]
    omega
  exact (hfb B hB δ ν hδ0 hδ1 hν).choose_spec c m hc hQB hco p

/-- **Finite-prime inflation:** fixed-base partly smooth lower bounds in every base `b ≥ 2`
imply `FinitePrimeLowerBound x`. -/
theorem finitePrime_of_fixedBase {x : ℝ}
    (hfb : ∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound x b) : FinitePrimeLowerBound x := by
  intro S δ ν hδ0 hδ1 hν
  by_cases hδeq : δ = 1
  · subst hδeq
    obtain ⟨Q, hQ⟩ := hfb 2 le_rfl 1 ν (by norm_num) le_rfl hν
    refine ⟨max Q 1, fun q hq _ p => ?_⟩
    have hq1 : 1 ≤ q := le_trans (le_max_right _ _) hq
    have hqQ : Q ≤ q * 2 ^ 0 := by simpa using le_trans (le_max_left _ _) hq
    have hco : (q : ℝ) ≤ ((q * 2 ^ 0 : ℕ) : ℝ) ^ (1 : ℝ) := by simp
    simpa using hQ q 0 hq1 hqQ hco p
  · have hδlt : δ < 1 := lt_of_le_of_ne hδ1 hδeq
    let S' := S.filter Nat.Prime
    have hS' : ∀ r ∈ S', 2 ≤ r := fun r hr => (Finset.mem_filter.mp hr).2.two_le
    let P := ∏ r ∈ S', r
    have hPpos : 0 < P := Finset.prod_pos fun r hr => by have := hS' r hr; omega
    have hPR : (0 : ℝ) < P := by exact_mod_cast hPpos
    have hP0 : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast hPpos)
    let ν₀ := (1 + δ + ν) / 2
    have hν₀ : 1 + δ < ν₀ := by dsimp [ν₀]; linarith
    have hν₀_pos : 0 < ν₀ := by linarith
    let κ := (ν - ν₀) / (2 * ν₀)
    have hκ : 0 < κ := div_pos (by dsimp [ν₀]; linarith) (by positivity)
    have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨K, htK⟩ := exists_nat_gt (Real.log (P : ℝ) / (κ * Real.log 2))
    have hK0 : 0 < (K : ℝ) := (div_nonneg hP0 (mul_pos hκ htwo).le).trans_lt htK
    have hK : 0 < K := by exact_mod_cast hK0
    have hcK := (div_lt_iff₀ (mul_pos hκ htwo)).mp htK
    let R := P ^ K
    obtain ⟨Q₀, hQ₀⟩ := uniform_fixedBase_lower_bound hfb R hδ0 hδ1 hν₀
    obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (Real.log (P : ℝ) / κ)))
    refine ⟨max (max Q₀ Q₁) 2, fun q hq hco p => ?_⟩
    have hq2 : 2 ≤ q := le_trans (le_max_right _ _) hq
    have hqQ₀ : Q₀ ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hq)
    have hqQ₁ : Q₁ ≤ q := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hq)
    have hqpos : 0 < q := by omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
    have hq1R : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    let s := smoothPart S q
    let c := cofactorPart S q
    have hqeq : c * s = q := cofactorPart_mul_smoothPart S hqpos.ne'
    have hcpos : 0 < c := cofactorPart_pos S hqpos
    have hspos : 0 < s := smoothPart_pos S q
    have hs2 : 2 ≤ s := by
      by_contra! hs1
      have hseq : s = 1 := by omega
      rw [hseq, mul_one] at hqeq
      have hqle : (q : ℝ) ≤ (q : ℝ) ^ δ := by simpa [c, hqeq] using hco
      have hlt : (q : ℝ) ^ δ < (q : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq1R hδlt
      rw [Real.rpow_one] at hlt
      linarith
    let L := ∑ r ∈ S', q.factorization r
    let m := L / K + 1
    obtain ⟨B, hB0, hBR, hdiv, hupper, hlower⟩ := covering hS' q.factorization hK
    change s ∣ B ^ m at hdiv
    change B ≤ R at hBR
    change B ^ m ≤ s * P ^ m at hupper
    change 2 ^ L ≤ s at hlower
    have hBm0 : 0 < B ^ m := pow_pos hB0 m
    have hsBm : s ≤ B ^ m := Nat.le_of_dvd hBm0 hdiv
    have hB2 : 2 ≤ B := by
      by_contra! hB1
      have hBeq : B = 1 := by omega
      rw [hBeq, one_pow] at hsBm
      omega
    obtain ⟨d, hd⟩ := hdiv
    have hd0 : 0 < d := by
      by_contra! hz
      have hdeq : d = 0 := by omega
      rw [hdeq, mul_zero] at hd
      omega
    let q' := c * B ^ m
    have hq'eq : q' = q * d := by
      dsimp only [q']
      rw [hd, ← mul_assoc, hqeq]
    have hqq' : q ≤ q' := by
      rw [hq'eq]
      exact Nat.le_mul_of_pos_right q hd0
    have hq'pos : 0 < q' := lt_of_lt_of_le hqpos hqq'
    have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'pos
    have hq'upper : q' ≤ q * P ^ m := by
      calc q' = c * B ^ m := rfl
        _ ≤ c * (s * P ^ m) := Nat.mul_le_mul_left c hupper
        _ = (c * s) * P ^ m := by ring
        _ = q * P ^ m := by rw [hqeq]
    have h2Lq : 2 ^ L ≤ q := hlower.trans (by
      rw [← hqeq]
      exact Nat.le_mul_of_pos_left s hcpos)
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ L)
      (show (2 : ℝ) ^ L ≤ q by exact_mod_cast h2Lq)
    rw [Real.log_pow] at hl
    have hu := Real.log_le_log hq'R
      (show (q' : ℝ) ≤ (q : ℝ) * (P : ℝ) ^ m by exact_mod_cast hq'upper)
    rw [Real.log_mul hqR.ne' (pow_pos hPR m).ne', Real.log_pow] at hu
    have hmK : ((L / K : ℕ) : ℝ) * K ≤ L := by exact_mod_cast Nat.div_mul_le_self L K
    have hcP : Real.log (P : ℝ) ≤ (K : ℝ) * (κ * Real.log 2) := hcK.le
    have hcost := mul_le_mul_of_nonneg_left hcP (Nat.cast_nonneg (L / K))
    have hscale := mul_le_mul_of_nonneg_right hmK (mul_pos hκ htwo).le
    have hscale' := mul_le_mul_of_nonneg_left hl hκ.le
    have hlogq : Real.log (P : ℝ) / κ ≤ Real.log (q : ℝ) := hQ₁ q hqQ₁
    have hadd : Real.log (P : ℝ) ≤ Real.log (q : ℝ) * κ := (div_le_iff₀ hκ).mp hlogq
    have hu' : Real.log (q' : ℝ) ≤ (1 + 2 * κ) * Real.log (q : ℝ) := by
      change _ ≤ _ + ((L / K + 1 : ℕ) : ℝ) * _ at hu
      push_cast at hu
      nlinarith only [hu, hcost, hscale, hscale', hadd]
    have hνeq : ν₀ * (1 + 2 * κ) = ν := by
      dsimp only [κ]
      field_simp [hν₀_pos.ne']
      ring
    have hExp : (q : ℝ) ^ (-ν) ≤ (q' : ℝ) ^ (-ν₀) := by
      rw [Real.rpow_def_of_pos hqR, Real.rpow_def_of_pos hq'R, Real.exp_le_exp]
      have hh := mul_le_mul_of_nonneg_left hu' hν₀_pos.le
      rw [← mul_assoc, hνeq] at hh
      linarith
    have hco' : (c : ℝ) ≤ (q' : ℝ) ^ δ :=
      hco.trans (Real.rpow_le_rpow hqR.le (by exact_mod_cast hqq') hδ0)
    have hfinal := hQ₀ B hB2 hBR c m hcpos (hqQ₀.trans hqq') hco' (p * (d : ℤ))
    have hdR : (d : ℝ) ≠ 0 := (show (0 : ℝ) < d by exact_mod_cast hd0).ne'
    have hqRne : (q : ℝ) ≠ 0 := hqR.ne'
    have hfrac : ((p * (d : ℤ) : ℤ) : ℝ) / (q' : ℝ) = (p : ℝ) / (q : ℝ) := by
      rw [hq'eq, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      field_simp [hqRne, hdR]
    calc (q : ℝ) ^ (-ν) ≤ (q' : ℝ) ^ (-ν₀) := hExp
      _ < |x - ((p * (d : ℤ) : ℤ) : ℝ) / (q' : ℝ)| := hfinal
      _ = |x - (p : ℝ) / (q : ℝ)| := by rw [hfrac]

/-! ## Exact equivalence between `FinitePrimeLowerBound` and `DenominatorRidoutBound` -/

/-- **Uniform denominator Ridout via a finite `ε`-net over `[0, 1]`:**
`FinitePrimeLowerBound x` implies `|x - p / q| > s_S(q) * q ^ (-(2 + ε))` for all large `q`. -/
theorem denominatorRidout_of_finitePrime {x : ℝ} (hx : FinitePrimeLowerBound x) :
    DenominatorRidoutBound x := by
  classical
  intro S ε hε
  obtain ⟨M, hMgt⟩ := exists_nat_gt (2 / ε)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos (by norm_num) hε) hMgt
    exact_mod_cast this
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hstep : 1 / (M : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ hMR (by norm_num)]
    have h1 := (div_lt_iff₀ hε).mp hMgt
    linarith
  let δ : ℕ → ℝ := fun k => (k : ℝ) / (M : ℝ)
  let Qof : ℕ → ℕ := fun k =>
    if hk : k ≤ M then
      (hx S (δ k) (1 + δ k + ε / 2)
        (div_nonneg (Nat.cast_nonneg k) hMR.le)
        ((div_le_one hMR).mpr (by exact_mod_cast hk))
        (by linarith)).choose
    else 0
  refine ⟨max ((Finset.range (M + 1)).sup Qof) 2, fun q hq p => ?_⟩
  have hq2 : 2 ≤ q := le_trans (le_max_right _ _) hq
  have hqSup : (Finset.range (M + 1)).sup Qof ≤ q := le_trans (le_max_left _ _) hq
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hcpos : (0 : ℝ) < cofactorPart S q := by exact_mod_cast cofactorPart_pos S hqpos
  have hc1 : (1 : ℝ) ≤ cofactorPart S q := by exact_mod_cast cofactorPart_pos S hqpos
  have hcq : (cofactorPart S q : ℝ) ≤ (q : ℝ) := by exact_mod_cast cofactorPart_le_self S q
  let α : ℝ := Real.log (cofactorPart S q : ℝ) / Real.log (q : ℝ)
  have hα0 : 0 ≤ α := div_nonneg (Real.log_nonneg hc1) hlogq.le
  have hα1 : α ≤ 1 := (div_le_one hlogq).mpr (Real.log_le_log hcpos hcq)
  let k : ℕ := ⌈α * (M : ℝ)⌉₊
  have hkM : k ≤ M := Nat.ceil_le.mpr (by nlinarith)
  have hα_le : α ≤ δ k := by
    dsimp only [δ, k]
    exact (le_div_iff₀ hMR).mpr (Nat.le_ceil _)
  have hδ_lt : δ k < α + ε / 2 := by
    have hlt : (k : ℝ) < α * (M : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hα0 hMR.le)
    have hdiv : (k : ℝ) / (M : ℝ) < α + 1 / (M : ℝ) := by
      rw [div_lt_iff₀ hMR]
      have : (α + 1 / (M : ℝ)) * (M : ℝ) = α * (M : ℝ) + 1 := by
        field_simp [hMR.ne']
      linarith
    linarith [hstep]
  have hco : (cofactorPart S q : ℝ) ≤ (q : ℝ) ^ (δ k) := by
    rw [Real.rpow_def_of_pos hqR]
    have hlogc : Real.log (cofactorPart S q : ℝ) ≤ Real.log (q : ℝ) * δ k := by
      have := (div_le_iff₀ hlogq).mp hα_le
      linarith
    calc (cofactorPart S q : ℝ) = Real.exp (Real.log (cofactorPart S q : ℝ)) :=
          (Real.exp_log hcpos).symm
      _ ≤ Real.exp (Real.log (q : ℝ) * δ k) := Real.exp_le_exp.mpr hlogc
  have hQk : Qof k ≤ q := (Finset.le_sup (Finset.mem_range.mpr (by omega : k < M + 1))).trans hqSup
  have hQk' : (hx S (δ k) (1 + δ k + ε / 2)
      (div_nonneg (Nat.cast_nonneg k) hMR.le)
      ((div_le_one hMR).mpr (by exact_mod_cast hkM))
      (by linarith)).choose ≤ q := by
    have hQkeq : Qof k = (hx S (δ k) (1 + δ k + ε / 2)
      (div_nonneg (Nat.cast_nonneg k) hMR.le)
      ((div_le_one hMR).mpr (by exact_mod_cast hkM))
      (by linarith)).choose := by simp [Qof, hkM]
    rwa [hQkeq] at hQk
  have hlow := (hx S (δ k) (1 + δ k + ε / 2)
      (div_nonneg (Nat.cast_nonneg k) hMR.le)
      ((div_le_one hMR).mpr (by exact_mod_cast hkM))
      (by linarith)).choose_spec q hQk' hco p
  have hq_alpha : (q : ℝ) ^ α = (cofactorPart S q : ℝ) := by
    rw [Real.rpow_def_of_pos hqR]
    have : Real.log (q : ℝ) * α = Real.log (cofactorPart S q : ℝ) := by
      dsimp only [α]; field_simp [hlogq.ne']
    rw [this, Real.exp_log hcpos]
  have hsmooth_eq : (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) = (q : ℝ) ^ (-(1 + α + ε)) := by
    have hprod : (cofactorPart S q : ℝ) * (smoothPart S q : ℝ) = (q : ℝ) := by
      exact_mod_cast cofactorPart_mul_smoothPart S hqpos.ne'
    have hs_eq : (smoothPart S q : ℝ) = (q : ℝ) ^ (1 - α) := by
      rw [Real.rpow_sub hqR, Real.rpow_one, hq_alpha]
      exact eq_div_of_mul_eq hcpos.ne' (by linarith)
    rw [hs_eq, ← Real.rpow_add hqR]
    congr 1; ring
  have hexp_le : (q : ℝ) ^ (-(1 + α + ε)) ≤ (q : ℝ) ^ (-(1 + δ k + ε / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) (by linarith)
  rw [hsmooth_eq]
  exact hexp_le.trans_lt hlow

/-- Exact converse: `DenominatorRidoutBound x` immediately implies `FinitePrimeLowerBound x`. -/
theorem finitePrime_of_denominatorRidout {x : ℝ} (hx : DenominatorRidoutBound x) :
    FinitePrimeLowerBound x := by
  intro S δ ν hδ0 hδ1 hν
  let ε := ν - (1 + δ)
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨Q, hQ⟩ := hx S ε hε
  refine ⟨max Q 1, fun q hq hco p => ?_⟩
  have hqQ : Q ≤ q := le_trans (le_max_left _ _) hq
  have hq1 : 1 ≤ q := le_trans (le_max_right _ _) hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hlow := hQ q hqQ p
  have hprod : (cofactorPart S q : ℝ) * (smoothPart S q : ℝ) = (q : ℝ) := by
    exact_mod_cast cofactorPart_mul_smoothPart S (by omega)
  have hsmooth_ge : (q : ℝ) ^ (1 - δ) ≤ (smoothPart S q : ℝ) := by
    have hmul : (q : ℝ) ^ δ * (q : ℝ) ^ (1 - δ) ≤ (q : ℝ) ^ δ * (smoothPart S q : ℝ) := by
      calc (q : ℝ) ^ δ * (q : ℝ) ^ (1 - δ)
          = (q : ℝ) := by rw [← Real.rpow_add hqR, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
        _ = (cofactorPart S q : ℝ) * (smoothPart S q : ℝ) := hprod.symm
        _ ≤ (q : ℝ) ^ δ * (smoothPart S q : ℝ) := mul_le_mul_of_nonneg_right hco (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hqR δ)
  have hpow : (q : ℝ) ^ (-ν) ≤ (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by
    calc (q : ℝ) ^ (-ν) = (q : ℝ) ^ (1 - δ) * (q : ℝ) ^ (-(2 + ε)) := by
          rw [← Real.rpow_add hqR]; congr 1; dsimp [ε]; ring
      _ ≤ (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) :=
          mul_le_mul_of_nonneg_right hsmooth_ge (Real.rpow_nonneg hqR.le _)
  exact hpow.trans_lt hlow

/-! ## Rational affine transfer -/

theorem finitePrime_transfer {x y : ℝ} (hx : FinitePrimeLowerBound x)
    (M : ℕ) (hM : 0 < M) (K : ℝ) (hK : 0 < K)
    (h : ∀ q : ℕ, 0 < q → ∀ p : ℤ, ∃ p' : ℤ,
      |x - (p' : ℝ) / ((M * q : ℕ) : ℝ)| ≤ K * |y - (p : ℝ) / q|) :
    FinitePrimeLowerBound y := by
  intro S δ ν hδ0 hδ1 hν
  let ν' := (1 + δ + ν) / 2
  have hν' : 1 + δ < ν' := by dsimp [ν']; linarith
  have hε : 0 < ν - ν' := by dsimp [ν']; linarith
  obtain ⟨Q₀, hQ₀⟩ := hx (S ∪ M.primeFactors) δ ν' hδ0 hδ1 hν'
  set C : ℝ := K⁻¹ * (M : ℝ) ^ (-ν') with hCdef
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hC : 0 < C := by positivity
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C⁻¹)
  refine ⟨max (max Q₀ Q₁) 1, fun q hq hco p => ?_⟩
  have hq0 : 0 < q := by omega
  have hq1 : Q₁ ≤ q := by omega
  have hqQ : Q₀ ≤ q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  obtain ⟨p', hp'⟩ := h q hq0 p
  have hMq : Q₀ ≤ M * q := le_trans hqQ (Nat.le_mul_of_pos_left q hM)
  have hcoM : (cofactorPart (S ∪ M.primeFactors) (M * q) : ℝ) ≤ ((M * q : ℕ) : ℝ) ^ δ := by
    have h1 : (cofactorPart (S ∪ M.primeFactors) (M * q) : ℝ) ≤ (cofactorPart S q : ℝ) := by
      exact_mod_cast cofactorPart_mul_le S hM hq0
    have h2 : (q : ℝ) ^ δ ≤ ((M * q : ℕ) : ℝ) ^ δ :=
      Real.rpow_le_rpow hqR.le (by exact_mod_cast Nat.le_mul_of_pos_left q hM) hδ0
    exact h1.trans (hco.trans h2)
  have hlow := hQ₀ (M * q) hMq hcoM p'
  have e1 : ((M * q : ℕ) : ℝ) ^ (-ν') = (M : ℝ) ^ (-ν') * (q : ℝ) ^ (-ν') := by
    push_cast
    exact Real.mul_rpow hMR.le hqR.le
  have e2 : (q : ℝ) ^ (-ν) = (q : ℝ) ^ (-ν') * ((q : ℝ) ^ (ν - ν'))⁻¹ := by
    rw [← Real.rpow_neg hqR.le, ← Real.rpow_add hqR]
    ring_nf
  have hinv : ((q : ℝ) ^ (ν - ν'))⁻¹ ≤ C := by
    rw [inv_le_comm₀ (by positivity) hC]
    exact hQ₁ q hq1
  calc (q : ℝ) ^ (-ν) = (q : ℝ) ^ (-ν') * ((q : ℝ) ^ (ν - ν'))⁻¹ := e2
    _ ≤ (q : ℝ) ^ (-ν') * C := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = K⁻¹ * ((M * q : ℕ) : ℝ) ^ (-ν') := by rw [e1, hCdef]; ring
    _ < K⁻¹ * (K * |y - (p : ℝ) / q|) :=
        mul_lt_mul_of_pos_left (hlow.trans_le hp') (inv_pos.mpr hK)
    _ = |y - (p : ℝ) / q| := by field_simp

theorem finitePrime_neg {x : ℝ} (hx : FinitePrimeLowerBound x) :
    FinitePrimeLowerBound (-x) := by
  refine finitePrime_transfer hx 1 one_pos 1 one_pos fun q _ p => ⟨-p, le_of_eq ?_⟩
  rw [one_mul, ← abs_neg]
  push_cast
  ring_nf

theorem finitePrime_add_rat {x : ℝ} (hx : FinitePrimeLowerBound x) (c : ℚ) :
    FinitePrimeLowerBound (x + c) := by
  refine finitePrime_transfer hx c.den c.pos 1 one_pos fun q hq p =>
    ⟨p * c.den - c.num * q, le_of_eq ?_⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdR : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.pos.ne'
  rw [one_mul]
  congr 1
  push_cast
  rw [Rat.cast_def]
  field_simp
  ring

theorem finitePrime_mul_rat {x : ℝ} (hx : FinitePrimeLowerBound x) (a : ℚ) (ha : 0 < a) :
    FinitePrimeLowerBound (a * x) := by
  have hnum : 0 < a.num := Rat.num_pos.mpr ha
  have hM : 0 < a.num.toNat := by omega
  have hA : ((a.num.toNat : ℕ) : ℝ) = (a.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum.le
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  refine finitePrime_transfer hx a.num.toNat hM (a : ℝ)⁻¹ (inv_pos.mpr haR) fun q hq p =>
    ⟨p * a.den, le_of_eq ?_⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdR : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
  have hnR : (a.num : ℝ) ≠ 0 := by exact_mod_cast hnum.ne'
  rw [← abs_of_pos (inv_pos.mpr haR), ← abs_mul]
  congr 1
  push_cast
  rw [hA, Rat.cast_def]
  field_simp

theorem finitePrime_affine {x : ℝ} (hx : FinitePrimeLowerBound x)
    (u : ℚ) (hu : u ≠ 0) (v : ℚ) :
    FinitePrimeLowerBound ((u : ℝ) * x + v) := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have h := finitePrime_add_rat
      (finitePrime_mul_rat (finitePrime_neg hx) (-u) (by linarith)) v
    have e : (u : ℝ) * x + v = ((-u : ℚ) : ℝ) * -x + v := by push_cast; ring
    rw [e]
    exact h
  · exact finitePrime_add_rat (finitePrime_mul_rat hx u hpos) v

theorem denominatorRidout_affine {x : ℝ} (hx : DenominatorRidoutBound x)
    (u : ℚ) (hu : u ≠ 0) (v : ℚ) :
    DenominatorRidoutBound ((u : ℝ) * x + v) :=
  denominatorRidout_of_finitePrime (finitePrime_affine (finitePrime_of_denominatorRidout hx) u hu v)

theorem fixedBase_of_finitePrime {x : ℝ} (hx : FinitePrimeLowerBound x)
    {b : ℕ} (hb : 2 ≤ b) : FixedBaseLowerBound x b := by
  intro δ ν hδ0 hδ1 hν
  obtain ⟨Q, hQ⟩ := hx b.primeFactors δ ν hδ0 hδ1 hν
  refine ⟨Q, fun c n hc hq hco p => ?_⟩
  have hco' : (cofactorPart b.primeFactors (c * b ^ n) : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ :=
    le_trans (by exact_mod_cast cofactorPart_le_of_mul_pow (by omega : 0 < b) hc subset_rfl) hco
  exact hQ (c * b ^ n) hq hco' p

theorem irrational_of_finitePrime {x : ℝ} (hx : FinitePrimeLowerBound x) : Irrational x := by
  rintro ⟨r, hr⟩
  obtain ⟨Q, hQ⟩ := hx (r.den * 2).primeFactors 0 2 le_rfl zero_le_one (by norm_num)
  have hden := r.pos
  have hQle : Q ≤ r.den * 2 ^ Q :=
    (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ hden)
  have hsub : (r.den * 2 ^ Q).primeFactors ⊆ (r.den * 2).primeFactors := by
    rw [Nat.primeFactors_mul hden.ne' (by positivity), Nat.primeFactors_mul hden.ne' (by norm_num)]
    apply Finset.union_subset_union subset_rfl
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · simp [h0]
    · rw [Nat.primeFactors_pow _ h0.ne']
  have hco : (cofactorPart (r.den * 2).primeFactors (r.den * 2 ^ Q) : ℝ) ≤
      ((r.den * 2 ^ Q : ℕ) : ℝ) ^ (0 : ℝ) := by
    rw [cofactorPart_eq_one_of_primeFactors_subset (mul_pos hden (by positivity)) hsub]
    simp
  have hlt := hQ (r.den * 2 ^ Q) hQle hco (r.num * 2 ^ Q)
  have hzero : |x - ((r.num * 2 ^ Q : ℤ) : ℝ) / ((r.den * 2 ^ Q : ℕ) : ℝ)| = 0 := by
    have hdR : (r.den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    rw [← hr, Rat.cast_def, abs_eq_zero, sub_eq_zero]
    push_cast
    field_simp
  rw [hzero] at hlt
  exact absurd hlt (not_lt.mpr (Real.rpow_nonneg (by positivity) _))

/-! ## Dirichlet sharpness (`= 1 + δ` for all `0 ≤ δ ≤ 1`) -/

/-- For `0 ≤ δ < 1`, a scaled Dirichlet approximation gives exponent `1 + δ`
with partly smooth denominators for every base power `b ^ n`. -/
theorem fixedBase_sharp {x : ℝ} (b : ℕ) (hb : 2 ≤ b) (n : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ p : ℤ, ∃ f : ℕ, 0 < f ∧
      (f : ℝ) ≤ ((f * b ^ n : ℕ) : ℝ) ^ δ ∧
      |x - (p : ℝ) / ((f * b ^ n : ℕ) : ℝ)| < ((f * b ^ n : ℕ) : ℝ) ^ (-(1 + δ)) := by
  let X := (b : ℝ) ^ n
  have hX : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let Y := X ^ (δ / (1 - δ))
  have hY : 1 ≤ Y := Real.one_le_rpow hX (div_nonneg hδ (by linarith))
  let M := ⌊Y⌋₊
  have hM : 0 < M := Nat.succ_le_iff.mp (Nat.le_floor (by simpa using hY))
  obtain ⟨p, f, hf, hfM, hclose⟩ := Real.exists_int_int_abs_mul_sub_le (X * x) hM
  let c := f.toNat
  have hc : 0 < c := by dsimp [c]; omega
  have hcF : (c : ℝ) = (f : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hf.le
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hcM : c ≤ M := by dsimp [c]; omega
  have hcY : (c : ℝ) ≤ Y := (by exact_mod_cast hcM : (c : ℝ) ≤ M).trans
    (Nat.floor_le (zero_lt_one.trans_le hY).le)
  have hce := Real.rpow_le_rpow hcR.le hcY (show 0 ≤ 1 - δ by linarith)
  have hYpow : Y ^ (1 - δ) = X ^ δ := by
    dsimp only [Y]
    rw [← Real.rpow_mul hX0.le]
    congr 1
    field_simp [show 1 - δ ≠ 0 by linarith]
  rw [hYpow] at hce
  have hco : (c : ℝ) ≤ ((c : ℝ) * X) ^ δ := by
    have hmul := mul_le_mul_of_nonneg_left hce (Real.rpow_nonneg hcR.le δ)
    rw [← Real.rpow_add hcR, show δ + (1 - δ) = 1 by ring, Real.rpow_one,
      ← Real.mul_rpow hcR.le hX0.le] at hmul
    exact hmul
  have hqy : ((c : ℝ) * X) ^ δ ≤ Y := by
    have hmul := mul_le_mul_of_nonneg_right hcY hX0.le
    have hpow := Real.rpow_le_rpow (mul_nonneg hcR.le hX0.le) hmul hδ
    have heq : (Y * X) ^ δ = Y := by
      dsimp only [Y]
      conv_lhs => arg 1; arg 2; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hX0, ← Real.rpow_mul hX0.le]
      congr 1
      field_simp [show 1 - δ ≠ 0 by linarith]
      ring
    exact hpow.trans_eq heq
  have hMY : Y < (M : ℝ) + 1 := Nat.lt_floor_add_one Y
  have hclose' : |((c : ℝ) * X) * x - p| ≤ 1 / ((M : ℝ) + 1) := by
    rw [hcF, mul_assoc]
    exact hclose
  have hq0 := mul_pos hcR hX0
  have he : |x - (p : ℝ) / ((c : ℝ) * X)| < ((c : ℝ) * X) ^ (-(1 + δ)) := by
    have hlt := hclose'.trans_lt (one_div_lt_one_div_of_lt (zero_lt_one.trans_le hY) hMY)
    have hle := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hq0 δ) hqy
    have hbound := hlt.trans_le hle
    have hrewrite : ((c : ℝ) * X) * x - p =
        ((c : ℝ) * X) * (x - (p : ℝ) / ((c : ℝ) * X)) := by field_simp
    rw [hrewrite, abs_mul, abs_of_pos hq0] at hbound
    have hdiv := (lt_div_iff₀ hq0).mpr (by simpa only [mul_comm] using hbound :
      |x - (p : ℝ) / ((c : ℝ) * X)| * ((c : ℝ) * X) < 1 / ((c : ℝ) * X) ^ δ)
    have hEq : 1 / ((c : ℝ) * X) ^ δ / ((c : ℝ) * X) =
        ((c : ℝ) * X) ^ (-(1 + δ)) := by
      rw [one_div, ← Real.rpow_neg hq0.le]
      conv_lhs => arg 2; rw [← Real.rpow_one ((c : ℝ) * X)]
      rw [← Real.rpow_sub hq0]
      congr 1; ring
    exact hEq ▸ hdiv
  exact ⟨p, c, hc, by simpa [X, Nat.cast_mul, Nat.cast_pow] using hco,
    by simpa [X, Nat.cast_mul, Nat.cast_pow] using he⟩

end ArctanPartlySmooth
