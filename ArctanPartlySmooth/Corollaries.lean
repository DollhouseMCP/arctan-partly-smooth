import Mathlib
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import ArctanPartlySmooth.Statements
import ArctanPartlySmooth.FinitePrimes

/-!
# Diophantine, continued-fraction, and digit-expansion corollaries

From `FinitePrimeLowerBound x` (equivalently `DenominatorRidoutBound x`), proves:
* `irrationalityExponent_eq_two`: `μ(x) = 2`.
* `baseExponent_eq_one`: `μ_b(x) = 1` (i.e. `v_b(x) = 0`) for every base `b ≥ 2`.
* `fixedBaseExponent_eq`, `finitePrimeExponent_eq`: exact sharpness `= 1 + δ` for `0 ≤ δ ≤ 1`.
* `convergentSmoothContent_of_finitePrime`: `s_S(q_k) = q_k^{o(1)}` and `v_ℓ(q_k) = o(log q_k)`
  for simple continued-fraction convergents `p_k / q_k`.
* `uniformPeriodicBlockBound_of_ridout`: uniform growing-period block bound
  `L < 2k + ε(n + k)` for ALL periods `k ≥ 1` once `n + k ≥ N(b, ε)` (genuinely requiring
  uniform denominator Ridout; rules out linear-length cubes and `(2 + η)`-powers!).
* `unboundedMixedRadixRunBound_of_finitePrime`: unbounded mixed-radix zero/top digit runs
  under `log c_S(Q_n) = o(log Q_n)`.
-/

set_option autoImplicit false

open Filter GenContFract
open scoped BigOperators Topology

namespace ArctanPartlySmooth

/-! ## Continued-fraction convergent infrastructure (for any irrational `x`) -/

private theorem cf_not_terminated {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ¬(GenContFract.of x).TerminatedAt n := by
  intro h
  obtain ⟨r, hr⟩ := GenContFract.exists_rat_eq_of_terminates (v := x) ⟨n, h⟩
  exact hx.ne_rat r hr

private theorem cf_integral_contsAux (x : ℝ) (n : ℕ) :
    ∃ c : GenContFract.Pair ℤ, (GenContFract.of x).contsAux n = c.map (↑) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · exact ⟨⟨1, 0⟩, by simp [contsAux, Pair.map]⟩
    · exact ⟨⟨⌊x⌋, 1⟩, by simp [contsAux, Pair.map, of_h_eq_floor]⟩
    · obtain ⟨p, hp⟩ := ih (n + 1) (by omega)
      cases hs : (GenContFract.of x).s.get? n with
      | none =>
        exact ⟨p, (contsAux_stable_of_terminated (n + 1).le_succ hs).trans hp⟩
      | some gp =>
        obtain ⟨pp, hpp⟩ := ih n (by omega)
        obtain ⟨ha, z, hb⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
        refine ⟨⟨z * p.a + pp.a, z * p.b + pp.b⟩, ?_⟩
        rw [contsAux_recurrence hs hpp hp, ha, hb]
        simp [Pair.map]

private theorem cf_integral_conts (x : ℝ) (n : ℕ) :
    ∃ a b : ℤ, (GenContFract.of x).nums n = (a : ℝ) ∧
      (GenContFract.of x).dens n = (b : ℝ) := by
  obtain ⟨c, hc⟩ := cf_integral_contsAux x (n + 1)
  rw [← nth_cont_eq_succ_nth_contAux] at hc
  exact ⟨c.a, c.b, congrArg Pair.a hc, congrArg Pair.b hc⟩

private theorem cf_den_eq {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ((x.convergent n).den : ℝ) = (GenContFract.of x).dens n := by
  obtain ⟨a, b, ha, hb⟩ := cf_integral_conts x n
  obtain ⟨c, d, hc, hd⟩ := cf_integral_conts x (n + 1)
  have hdet := (SimpContFract.of x).determinant (cf_not_terminated hx n)
  change (GenContFract.of x).nums n * (GenContFract.of x).dens (n + 1) -
    (GenContFract.of x).dens n * (GenContFract.of x).nums (n + 1) = _ at hdet
  rw [ha, hb, hc, hd] at hdet
  have hdet' : a * d - b * c = (-1 : ℤ) ^ (n + 1) := by exact_mod_cast hdet
  have hcop : IsCoprime a b := by
    refine ⟨d * (-1) ^ (n + 1), -c * (-1) ^ (n + 1), ?_⟩
    calc
      _ = (a * d - b * c) * (-1) ^ (n + 1) := by ring
      _ = 1 := by rw [hdet', ← mul_pow]; simp
  have hpos : 0 < b := by
    have h := GenContFract.succ_nth_fib_le_of_nth_den (n := n)
      (Or.inr (cf_not_terminated hx (n - 1)))
    rw [hb] at h
    have h' : (0 : ℝ) < Nat.fib (n + 1) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
    exact_mod_cast h'.trans_le h
  have hconv : x.convergent n = (a : ℚ) / b := by
    apply Rat.cast_injective (α := ℝ)
    rw [← Real.convs_eq_convergent, GenContFract.conv_eq_num_div_den, ha, hb]
    norm_cast
  rw [hconv, hb]
  exact_mod_cast Rat.den_div_eq_of_coprime hpos (Int.isCoprime_iff_nat_coprime.mp hcop)

theorem convergent_den_tendsto {x : ℝ} (hx : Irrational x) :
    Tendsto (fun n => (x.convergent n).den) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop (max B 5)] with n hn
  have h := GenContFract.succ_nth_fib_le_of_nth_den (n := n)
    (Or.inr (cf_not_terminated hx (n - 1)))
  rw [← cf_den_eq hx n] at h
  calc
    B ≤ n := (le_max_left _ _).trans hn
    _ ≤ Nat.fib (n + 1) := (Nat.le_fib_self ((le_max_right _ _).trans hn)).trans Nat.fib_le_fib_succ
    _ ≤ (x.convergent n).den := by exact_mod_cast h

theorem convergent_error_le {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |x - ((x.convergent n).num : ℝ) / (x.convergent n).den| ≤
      ((x.convergent n).den : ℝ) ^ (-(2 : ℝ)) := by
  have hp : (0 : ℝ) < (x.convergent n).den := by exact_mod_cast (x.convergent n).pos
  have hmono := GenContFract.of_den_mono (v := x) (n := n)
  have h := GenContFract.abs_sub_convs_le (cf_not_terminated hx n)
  rw [Real.convs_eq_convergent, ← cf_den_eq hx n] at h
  rw [← cf_den_eq hx n] at hmono
  rw [← Rat.cast_def, Real.rpow_neg hp.le, Real.rpow_two, ← one_div]
  apply h.trans
  apply one_div_le_one_div_of_le (sq_pos_of_pos hp)
  rw [sq]
  exact mul_le_mul_of_nonneg_left hmono hp.le

/-! ## Exponents and sharpness: `μ(x) = 2`, `μ_b(x) = 1`, partly smooth exponent `= 1 + δ` -/

theorem fixedBase_sharp_unbounded {x : ℝ} (hirr : Irrational x)
    {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (Q : ℕ) :
    ∃ c n : ℕ, ∃ p : ℤ,
      1 ≤ c ∧ Q ≤ c * b ^ n ∧ (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ ∧
      |x - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)| ≤ ((c * b ^ n : ℕ) : ℝ) ^ (-(1 + δ)) := by
  by_cases hδeq : δ = 1
  · subst hδeq
    obtain ⟨k, hk⟩ := (convergent_den_tendsto hirr).eventually_ge_atTop (max Q 1) |>.exists
    let q := (x.convergent k).den
    let p := (x.convergent k).num
    have hq1 : 1 ≤ q := le_trans (le_max_right _ _) hk
    have hqQ : Q ≤ q := le_trans (le_max_left _ _) hk
    refine ⟨q, 0, p, hq1, by simpa using hqQ, by simp, ?_⟩
    simpa only [pow_zero, mul_one, show (1 : ℝ) + 1 = 2 by norm_num] using
      convergent_error_le hirr k
  · have hδlt : δ < 1 := lt_of_le_of_ne hδ1 hδeq
    obtain ⟨p, f, hf, hco, hlt⟩ := fixedBase_sharp (x := x) b hb Q δ hδ0 hδlt
    have hQb : Q ≤ b ^ Q := (Nat.lt_pow_self (by omega : 1 < b)).le
    have hQfb : Q ≤ f * b ^ Q := hQb.trans (Nat.le_mul_of_pos_left _ hf)
    exact ⟨f, Q, p, hf, hQfb, hco, hlt.le⟩

theorem fixedBaseExponent_eq {x : ℝ} (hx : FinitePrimeLowerBound x)
    {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    fixedBaseExponent x b δ = 1 + δ := by
  have hirr := irrational_of_finitePrime hx
  have hfb := fixedBase_of_finitePrime hx hb
  set A := {ν : ℝ | ∀ Q : ℕ, ∃ c n : ℕ, ∃ p : ℤ,
    1 ≤ c ∧ Q ≤ c * b ^ n ∧ (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ ∧
    |x - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)| ≤ ((c * b ^ n : ℕ) : ℝ) ^ (-ν)}
  have hmem : 1 + δ ∈ A := fun Q => fixedBase_sharp_unbounded hirr hb hδ0 hδ1 Q
  have hupper : ∀ ν ∈ A, ν ≤ 1 + δ := by
    intro ν hν
    by_contra! hgt
    obtain ⟨Q, hQ⟩ := hfb δ ν hδ0 hδ1 hgt
    obtain ⟨c, n, p, hc, hq, hco, hle⟩ := hν Q
    exact not_lt_of_ge hle (hQ c n hc hq hco p)
  exact le_antisymm (csSup_le ⟨1 + δ, hmem⟩ hupper) (le_csSup ⟨1 + δ, hupper⟩ hmem)

theorem finitePrimeExponent_eq {x : ℝ} (hx : FinitePrimeLowerBound x)
    {S : Finset ℕ} (hS : ∃ p ∈ S, Nat.Prime p) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    finitePrimeExponent x S δ = 1 + δ := by
  obtain ⟨ℓ, hℓS, hℓp⟩ := hS
  have hirr := irrational_of_finitePrime hx
  set A := {ν : ℝ | ∀ Q : ℕ, ∃ q : ℕ, ∃ p : ℤ,
    Q ≤ q ∧ (cofactorPart S q : ℝ) ≤ (q : ℝ) ^ δ ∧
    |x - (p : ℝ) / (q : ℝ)| ≤ (q : ℝ) ^ (-ν)}
  have hmem : 1 + δ ∈ A := by
    intro Q
    obtain ⟨c, n, p, hc, hq, hco, hle⟩ := fixedBase_sharp_unbounded hirr hℓp.two_le hδ0 hδ1 Q
    have hsub : ℓ.primeFactors ⊆ S := by
      rw [hℓp.primeFactors]
      exact Finset.singleton_subset_iff.mpr hℓS
    have hco' : (cofactorPart S (c * ℓ ^ n) : ℝ) ≤ ((c * ℓ ^ n : ℕ) : ℝ) ^ δ :=
      le_trans (by exact_mod_cast cofactorPart_le_of_mul_pow hℓp.pos hc hsub) hco
    exact ⟨c * ℓ ^ n, p, hq, hco', hle⟩
  have hupper : ∀ ν ∈ A, ν ≤ 1 + δ := by
    intro ν hν
    by_contra! hgt
    obtain ⟨Q, hQ⟩ := hx S δ ν hδ0 hδ1 hgt
    obtain ⟨q, p, hq, hco, hle⟩ := hν Q
    exact not_lt_of_ge hle (hQ q hq hco p)
  exact le_antisymm (csSup_le ⟨1 + δ, hmem⟩ hupper) (le_csSup ⟨1 + δ, hupper⟩ hmem)

/-- Classical irrationality exponent `μ(x) = 2`. -/
theorem irrationalityExponent_eq_two {x : ℝ} (hx : FinitePrimeLowerBound x) :
    irrationalityExponent x = 2 := by
  have hirr := irrational_of_finitePrime hx
  set A := {ν : ℝ | ∀ Q : ℕ, ∃ q : ℕ, ∃ p : ℤ,
    Q ≤ q ∧ |x - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν)}
  have hmem : (2 : ℝ) ∈ A := by
    intro Q
    obtain ⟨k, hk⟩ := (convergent_den_tendsto hirr).eventually_ge_atTop Q |>.exists
    exact ⟨(x.convergent k).den, (x.convergent k).num, hk, convergent_error_le hirr k⟩
  have hupper : ∀ ν ∈ A, ν ≤ 2 := by
    intro ν hν
    by_contra! hgt
    obtain ⟨Q, hQ⟩ := hx ∅ 1 ν zero_le_one le_rfl (by linarith)
    obtain ⟨q, p, hq, hle⟩ := hν Q
    have hco : (cofactorPart ∅ q : ℝ) ≤ (q : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact_mod_cast cofactorPart_le_self ∅ q
    exact not_lt_of_ge hle (hQ q hq hco p)
  exact le_antisymm (csSup_le ⟨2, hmem⟩ hupper) (le_csSup ⟨2, hupper⟩ hmem)

/-- Restricted base-`b` irrationality exponent `μ_b(x) = 1` (i.e. `v_b(x) = 0`). -/
theorem baseExponent_eq_one {x : ℝ} (hx : FinitePrimeLowerBound x)
    {b : ℕ} (hb : 2 ≤ b) : baseExponent b x = 1 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hfb := fixedBase_of_finitePrime hx hb
  set A := {ν : ℝ | ∃ᶠ n : ℕ in atTop, ∃ p : ℤ,
    |x - (p : ℝ) / (b : ℝ) ^ n| ≤ (b : ℝ) ^ (-(ν * n))}
  have hupper : ∀ ν ∈ A, ν ≤ 1 := by
    intro ν hν
    by_contra! hgt
    obtain ⟨Q, hQ⟩ := hfb 0 ν le_rfl zero_le_one (by linarith)
    have hev : ∀ᶠ n : ℕ in atTop, Q ≤ b ^ n := by
      filter_upwards [eventually_ge_atTop Q] with n hn
      exact hn.trans (Nat.lt_pow_self (by omega : 1 < b)).le
    obtain ⟨n, ⟨p, hp⟩, hbn⟩ := (hν.and_eventually hev).exists
    have hstrict := hQ 1 n le_rfl (by simpa using hbn) (by simp) p
    have heq : ((1 * b ^ n : ℕ) : ℝ) ^ (-ν) = (b : ℝ) ^ (-(ν * n)) := by
      rw [one_mul, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hbR.le]
      ring_nf
    rw [heq, one_mul, Nat.cast_pow] at hstrict
    exact not_lt_of_ge hp hstrict
  have hone : (1 : ℝ) ∈ A := by
    apply Filter.Frequently.of_forall
    intro n
    have hq : (0 : ℝ) < (b : ℝ) ^ n := by positivity
    refine ⟨⌊x * (b : ℝ) ^ n⌋, ?_⟩
    have hlo := Int.floor_le (x * (b : ℝ) ^ n)
    have hhi := Int.lt_floor_add_one (x * (b : ℝ) ^ n)
    have hnonneg := sub_nonneg.mpr ((div_le_iff₀ hq).2 hlo)
    rw [abs_of_nonneg hnonneg, one_mul, Real.rpow_neg hbR.le, Real.rpow_natCast, ← one_div,
      sub_le_iff_le_add', ← add_div, le_div_iff₀ hq]
    linarith
  exact le_antisymm (csSup_le ⟨1, hone⟩ hupper) (le_csSup ⟨1, hupper⟩ hone)

/-! ## Corollary A: Fixed-prime content of continued-fraction convergents -/

theorem convergent_smoothPart_lt_rpow {x : ℝ} (hx : FinitePrimeLowerBound x)
    (S : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (smoothPart S (x.convergent k).den : ℝ) < ((x.convergent k).den : ℝ) ^ ε := by
  have hirr := irrational_of_finitePrime hx
  let ε' : ℝ := min ε (1 / 2)
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'half : ε' ≤ 1 / 2 := min_le_right _ _
  let δ : ℝ := 1 - ε'
  let ν : ℝ := 2 - ε' / 2
  obtain ⟨Q, hQ⟩ := hx S δ ν (by dsimp [δ]; linarith) (by dsimp [δ]; linarith) (by dsimp [δ, ν]; linarith)
  filter_upwards [(convergent_den_tendsto hirr).eventually_ge_atTop (max Q 2)] with k hk
  set q : ℕ := (x.convergent k).den
  have hqQ : Q ≤ q := le_trans (le_max_left _ _) hk
  have hq2 : 2 ≤ q := le_trans (le_max_right _ _) hk
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  by_contra hge
  push Not at hge
  have hs_ge' : (q : ℝ) ^ ε' ≤ (smoothPart S q : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hq1R hε'le).trans hge
  have hqeq : (cofactorPart S q : ℝ) * (smoothPart S q : ℝ) = (q : ℝ) := by
    exact_mod_cast cofactorPart_mul_smoothPart S hqpos.ne'
  have hco : (cofactorPart S q : ℝ) ≤ (q : ℝ) ^ δ := by
    have hmul : (cofactorPart S q : ℝ) * (q : ℝ) ^ ε' ≤ (q : ℝ) ^ δ * (q : ℝ) ^ ε' := by
      calc (cofactorPart S q : ℝ) * (q : ℝ) ^ ε'
          ≤ (cofactorPart S q : ℝ) * (smoothPart S q : ℝ) :=
            mul_le_mul_of_nonneg_left hs_ge' (Nat.cast_nonneg _)
        _ = (q : ℝ) := hqeq
        _ = (q : ℝ) ^ (δ + ε') := by rw [show δ + ε' = 1 by dsimp [δ]; ring, Real.rpow_one]
        _ = (q : ℝ) ^ δ * (q : ℝ) ^ ε' := Real.rpow_add hqR δ ε'
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hqR ε')
  have hlow := hQ q hqQ hco (x.convergent k).num
  have hconv := convergent_error_le hirr k
  have hpow : (q : ℝ) ^ (-(2 : ℝ)) ≤ (q : ℝ) ^ (-ν) :=
    Real.rpow_le_rpow_of_exponent_le hq1R (by dsimp [ν]; linarith)
  exact not_lt_of_ge (hconv.trans hpow) hlow

theorem convergentSmoothContent_of_finitePrime {x : ℝ} (hx : FinitePrimeLowerBound x) :
    ConvergentSmoothContent x := by
  have hirr := irrational_of_finitePrime hx
  have hlog_ratio : ∀ S : Finset ℕ, Tendsto (fun k : ℕ =>
      Real.log (smoothPart S (x.convergent k).den : ℝ) /
        Real.log ((x.convergent k).den : ℝ)) atTop (𝓝 0) := by
    intro S
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((convergent_smoothPart_lt_rpow hx S hε).and
        ((convergent_den_tendsto hirr).eventually_ge_atTop 2))
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨hlt, hq2⟩ := hN k hk
    set q : ℕ := (x.convergent k).den
    have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have hspos : (0 : ℝ) < smoothPart S q := by exact_mod_cast smoothPart_pos S q
    have hs1 : (1 : ℝ) ≤ smoothPart S q := by exact_mod_cast smoothPart_pos S q
    have hlog_lt : Real.log (smoothPart S q : ℝ) < ε * Real.log (q : ℝ) := by
      have h := Real.log_lt_log hspos hlt
      rwa [Real.log_rpow hqR] at h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hs1) hlogq.le)]
    exact (div_lt_iff₀ hlogq).mpr hlog_lt
  refine ⟨hlog_ratio, fun ℓ hℓ => ?_⟩
  have hlogℓ : 0 < Real.log (ℓ : ℝ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  have hscaled : Tendsto (fun k : ℕ =>
      (Real.log (smoothPart {ℓ} (x.convergent k).den : ℝ) /
        Real.log ((x.convergent k).den : ℝ)) / Real.log (ℓ : ℝ)) atTop (𝓝 0) := by
    simpa using (hlog_ratio {ℓ}).div_const (Real.log (ℓ : ℝ))
  refine squeeze_zero' ?_ ?_ hscaled
  · filter_upwards [(convergent_den_tendsto hirr).eventually_ge_atTop 2] with k hk
    have hlogq : 0 < Real.log ((x.convergent k).den : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < (x.convergent k).den))
    exact div_nonneg (Nat.cast_nonneg _) hlogq.le
  · filter_upwards [(convergent_den_tendsto hirr).eventually_ge_atTop 2] with k hk
    have hsmooth : smoothPart {ℓ} (x.convergent k).den =
        ℓ ^ (x.convergent k).den.factorization ℓ := by
      unfold smoothPart
      simp only [Finset.filter_singleton, hℓ, ↓reduceIte, Finset.prod_singleton]
    rw [hsmooth, Nat.cast_pow, Real.log_pow, mul_div_right_comm, mul_div_cancel_right₀ _ hlogℓ.ne']

/-! ## Corollary B: Uniform growing-period block bound `L < 2k + ε(n + k)` -/

/-- Exact telescoping identity for a `k`-periodic block of base-`b` digits:
if `d_{n+j+k} = d_{n+j}` for all `j < t`, then
`⌊b^{n+k+t} x⌋ - ⌊b^{n+t} x⌋ = b^t * (⌊b^{n+k} x⌋ - ⌊b^n x⌋)`. -/
private theorem periodic_block_floor_identity (b : ℕ) (x : ℝ) (n k t : ℕ)
    (hper : ∀ j < t, baseDigit b x (n + j + k) = baseDigit b x (n + j)) :
    ⌊(b : ℝ) ^ (n + k + t) * x⌋ - ⌊(b : ℝ) ^ (n + t) * x⌋ =
      (b : ℤ) ^ t * (⌊(b : ℝ) ^ (n + k) * x⌋ - ⌊(b : ℝ) ^ n * x⌋) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hlast := hper t (Nat.lt_succ_self t)
    unfold baseDigit at hlast
    have hprev := ih fun j hj => hper j (Nat.lt_succ_of_lt hj)
    have h1 : n + t + k + 1 = n + k + (t + 1) := by omega
    have h2 : n + t + k = n + k + t := by omega
    rw [h1, h2] at hlast
    have hstep : ⌊(b : ℝ) ^ (n + k + (t + 1)) * x⌋ - ⌊(b : ℝ) ^ (n + (t + 1)) * x⌋ =
        (b : ℤ) * (⌊(b : ℝ) ^ (n + k + t) * x⌋ - ⌊(b : ℝ) ^ (n + t) * x⌋) := by
      linear_combination hlast
    rw [hstep, hprev, pow_succ']
    ring

/-- A `k`-periodic block of length `L = k + t` (`k ≥ 1`) starting at position `n` gives
a rational approximation `p / ((b^k - 1) * b^n)` with error `< 1 / ((b^k - 1) * b^{n+t})`. -/
theorem periodic_block_approx {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (n k t : ℕ) (hk : 1 ≤ k)
    (hper : ∀ j < t, baseDigit b x (n + j + k) = baseDigit b x (n + j)) :
    ∃ p : ℤ,
      |x - (p : ℝ) / (((b ^ k - 1) * b ^ n : ℕ) : ℝ)| <
        1 / (((b ^ k - 1 : ℕ) : ℝ) * (b : ℝ) ^ (n + t)) := by
  let p : ℤ := ⌊(b : ℝ) ^ (n + k) * x⌋ - ⌊(b : ℝ) ^ n * x⌋
  refine ⟨p, ?_⟩
  have hbk1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  have hbk2 : 2 ≤ b ^ k := (hb.trans (Nat.le_self_pow (by omega : k ≠ 0) b))
  have hbk_pos : (0 : ℝ) < ((b ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < b ^ k - 1 by omega)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hq_pos : (0 : ℝ) < (((b ^ k - 1) * b ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_pos hbk_pos (pow_pos hb_pos n)
  have hdenom_pos : (0 : ℝ) < ((b ^ k - 1 : ℕ) : ℝ) * (b : ℝ) ^ (n + t) :=
    mul_pos hbk_pos (pow_pos hb_pos (n + t))
  have hid : (⌊(b : ℝ) ^ (n + k + t) * x⌋ : ℝ) - (⌊(b : ℝ) ^ (n + t) * x⌋ : ℝ) =
      (b : ℝ) ^ t * (p : ℝ) := by
    dsimp only [p]
    exact_mod_cast periodic_block_floor_identity b x n k t hper
  have hlo1 := Int.floor_le ((b : ℝ) ^ (n + k + t) * x)
  have hhi1 := Int.lt_floor_add_one ((b : ℝ) ^ (n + k + t) * x)
  have hlo2 := Int.floor_le ((b : ℝ) ^ (n + t) * x)
  have hhi2 := Int.lt_floor_add_one ((b : ℝ) ^ (n + t) * x)
  have habs : |((b : ℝ) ^ (n + k + t) * x - (b : ℝ) ^ (n + t) * x) - (b : ℝ) ^ t * (p : ℝ)| < 1 := by
    rw [← hid, abs_lt]
    constructor <;> linarith
  have hcast : ((b ^ k - 1 : ℕ) : ℝ) = (b : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub hbk1, Nat.cast_pow, Nat.cast_one]
  have hmul : (((b ^ k - 1 : ℕ) : ℝ) * (b : ℝ) ^ (n + t)) *
      (x - (p : ℝ) / (((b ^ k - 1) * b ^ n : ℕ) : ℝ)) =
      ((b : ℝ) ^ (n + k + t) * x - (b : ℝ) ^ (n + t) * x) - (b : ℝ) ^ t * (p : ℝ) := by
    have hq_eq : (((b ^ k - 1) * b ^ n : ℕ) : ℝ) = ((b ^ k - 1 : ℕ) : ℝ) * (b : ℝ) ^ n := by
      rw [Nat.cast_mul, Nat.cast_pow]
    rw [hq_eq, mul_sub]
    have h1 : (((b ^ k - 1 : ℕ) : ℝ) * (b : ℝ) ^ (n + t)) *
        ((p : ℝ) / (((b ^ k - 1 : ℕ) : ℝ) * (b : ℝ) ^ n)) = (b : ℝ) ^ t * (p : ℝ) := by
      rw [pow_add]
      field_simp [hbk_pos.ne', (pow_pos hb_pos n).ne']
    rw [h1, hcast, show n + k + t = n + t + k by omega, pow_add (b : ℝ) (n + t) k]
    ring
  rw [lt_div_iff₀ hdenom_pos, mul_comm, ← abs_of_pos hdenom_pos, ← abs_mul, hmul]
  exact habs

/-- **Corollary B (Uniform growing-period block bound):**
from `DenominatorRidoutBound x`, every `k`-periodic block of length `L` starting at `n`
satisfies `L < 2k + ε(n + k)` uniformly for ALL `k ≥ 1` once `n + k ≥ N(b, ε)`. -/
theorem uniformPeriodicBlockBound_of_ridout {x : ℝ} (hx : DenominatorRidoutBound x) :
    UniformPeriodicBlockBound x := by
  intro b hb ε hε
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans hb1
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  obtain ⟨Q, hQ⟩ := hx b.primeFactors (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.log 2 / ((ε / 2) * Real.log (b : ℝ)))
  refine ⟨max (Q + 2) (max N₁ 1), fun n k L hk hnk hper => ?_⟩
  by_cases hL : L ≤ k
  · have hpos : 0 < ε * ((n + k : ℕ) : ℝ) := mul_pos hε (by exact_mod_cast (show 0 < n + k by omega))
    have hkR : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast hL
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  · let t := L - k
    have ht_eq : k + t = L := by omega
    have hper' : ∀ j < t, baseDigit b x (n + j + k) = baseDigit b x (n + j) := fun j hj =>
      hper j (by omega)
    obtain ⟨p, hp⟩ := periodic_block_approx hb x n k t hk hper'
    let q := (b ^ k - 1) * b ^ n
    have hbk2 : 2 ≤ b ^ k := hb.trans (Nat.le_self_pow (by omega : k ≠ 0) b)
    have hbk1 : 1 ≤ b ^ k := by omega
    have hbk_pos : 0 < b ^ k - 1 := by omega
    have hq_ge_half : (b : ℝ) ^ (n + k) ≤ 2 * (q : ℝ) := by
      have h1 : b ^ k ≤ 2 * (b ^ k - 1) := by omega
      have h2 : b ^ (n + k) ≤ 2 * q := by
        dsimp only [q]
        rw [pow_add, mul_comm (b ^ n)]
        calc b ^ k * b ^ n ≤ (2 * (b ^ k - 1)) * b ^ n := Nat.mul_le_mul_right _ h1
          _ = 2 * ((b ^ k - 1) * b ^ n) := by ring
      exact_mod_cast h2
    have hq_lt : (q : ℝ) < (b : ℝ) ^ (n + k) := by
      have h1 : q < b ^ (n + k) := by
        dsimp only [q]
        rw [pow_add, mul_comm (b ^ n)]
        exact Nat.mul_lt_mul_of_pos_right (by omega : b ^ k - 1 < b ^ k) (pow_pos (by omega : 0 < b) n)
      exact_mod_cast h1
    have hq_Q : Q ≤ q := by
      have hnk_ge : Q + 2 ≤ n + k := le_trans (le_max_left _ _) hnk
      have hpow : 2 * (n + k - 1) ≤ b ^ (n + k) := by
        have h2pow : n + k ≤ 2 ^ (n + k - 1) := by
          have : n + k - 1 < 2 ^ (n + k - 1) := Nat.lt_two_pow_self
          omega
        have hbpow : 2 ^ (n + k) ≤ b ^ (n + k) := Nat.pow_le_pow_left hb _
        have h2eq : 2 ^ (n + k) = 2 * 2 ^ (n + k - 1) := by
          conv_lhs => rw [show n + k = (n + k - 1) + 1 by omega]
          rw [pow_succ']
        omega
      have h2q : b ^ (n + k) ≤ 2 * q := by exact_mod_cast hq_ge_half
      omega
    have hlow := hQ q hq_Q p
    have hsmooth : (b : ℝ) ^ n ≤ (smoothPart b.primeFactors q : ℝ) := by
      have hdvd : b ^ n ∣ smoothPart b.primeFactors q :=
        pow_dvd_smoothPart_of_primeFactors_subset (by omega : 0 < b) hbk_pos subset_rfl
      exact_mod_cast Nat.le_of_dvd (smoothPart_pos _ _) hdvd
    have hq_pos : (0 : ℝ) < q := by
      have : 0 < q := mul_pos hbk_pos (pow_pos (by omega : 0 < b) n)
      exact_mod_cast this
    have hq_pow : ((b : ℝ) ^ (n + k)) ^ (-(2 + ε / 2)) < (q : ℝ) ^ (-(2 + ε / 2)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hq_pos.le]
      exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
        (Real.rpow_lt_rpow hq_pos.le hq_lt (by linarith))
    have hupper : 1 / (((b ^ k - 1 : ℕ) : ℝ) * (b : ℝ) ^ (n + t)) ≤ 2 / (b : ℝ) ^ (n + L) := by
      have hbk_half : (b : ℝ) ^ k ≤ 2 * ((b ^ k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show b ^ k ≤ 2 * (b ^ k - 1) by omega)
      rw [div_le_div_iff₀ (mul_pos (by exact_mod_cast hbk_pos) (pow_pos hb0 _)) (pow_pos hb0 _),
        one_mul, show n + L = n + t + k by omega, pow_add (b : ℝ) (n + t) k]
      nlinarith [pow_pos hb0 (n + t)]
    have hchain : (b : ℝ) ^ n * ((b : ℝ) ^ (n + k)) ^ (-(2 + ε / 2)) < 2 / (b : ℝ) ^ (n + L) := by
      calc (b : ℝ) ^ n * ((b : ℝ) ^ (n + k)) ^ (-(2 + ε / 2))
          < (b : ℝ) ^ n * (q : ℝ) ^ (-(2 + ε / 2)) :=
            mul_lt_mul_of_pos_left hq_pow (pow_pos hb0 n)
        _ ≤ (smoothPart b.primeFactors q : ℝ) * (q : ℝ) ^ (-(2 + ε / 2)) :=
            mul_le_mul_of_nonneg_right hsmooth (Real.rpow_nonneg hq_pos.le _)
        _ < |x - (p : ℝ) / q| := hlow
        _ < 1 / (((b ^ k - 1 : ℕ) : ℝ) * (b : ℝ) ^ (n + t)) := hp
        _ ≤ 2 / (b : ℝ) ^ (n + L) := hupper
    have h2_le : (2 : ℝ) < (b : ℝ) ^ ((ε / 2) * ((n + k : ℕ) : ℝ)) := by
      have hN1_le : (N₁ : ℝ) ≤ ((n + k : ℕ) : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnk)
      have hlog2_lt : Real.log 2 < (ε / 2) * ((n + k : ℕ) : ℝ) * Real.log (b : ℝ) := by
        have := (div_lt_iff₀ (mul_pos (half_pos hε) hlogb)).mp hN₁
        nlinarith [mul_pos (half_pos hε) hlogb]
      rw [Real.rpow_def_of_pos hb0]
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ < Real.exp (Real.log (b : ℝ) * ((ε / 2) * ((n + k : ℕ) : ℝ))) :=
          Real.exp_lt_exp.mpr (by linarith)
    have hrpow_lt : (b : ℝ) ^ ((n : ℝ) + ((n + L : ℕ) : ℝ) - (2 + ε / 2) * ((n + k : ℕ) : ℝ)) <
        (b : ℝ) ^ ((ε / 2) * ((n + k : ℕ) : ℝ)) := by
      have hmul := (lt_div_iff₀ (pow_pos hb0 (n + L))).mp hchain
      have hlt2 := hmul.trans h2_le
      have hlhs : (b : ℝ) ^ n * ((b : ℝ) ^ (n + k)) ^ (-(2 + ε / 2)) * (b : ℝ) ^ (n + L) =
          (b : ℝ) ^ ((n : ℝ) + ((n + L : ℕ) : ℝ) - (2 + ε / 2) * ((n + k : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (b : ℝ) n, ← Real.rpow_natCast (b : ℝ) (n + k),
          ← Real.rpow_natCast (b : ℝ) (n + L), ← Real.rpow_mul hb0.le,
          ← Real.rpow_add hb0, ← Real.rpow_add hb0]
        congr 1; ring
      rwa [hlhs] at hlt2
    have hexp := (Real.rpow_lt_rpow_left_iff hb1).mp hrpow_lt
    push_cast at hexp ⊢
    linarith

/-! ## Corollary C: Unbounded mixed-radix logarithmic run length -/

theorem mixedRadixProd_succ (b : ℕ → ℕ) (n : ℕ) :
    mixedRadixProd b (n + 1) = mixedRadixProd b n * b n := by
  unfold mixedRadixProd
  rw [Finset.prod_range_succ]

theorem mixedRadixProd_add (b : ℕ → ℕ) (n L : ℕ) :
    mixedRadixProd b (n + L) = mixedRadixProd b n * ∏ j ∈ Finset.range L, b (n + j) := by
  induction L with
  | zero => simp [mixedRadixProd]
  | succ L ih =>
    rw [← Nat.add_assoc, mixedRadixProd_succ, ih, Finset.prod_range_succ, mul_assoc]

theorem mixedRadixProd_pos {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) (n : ℕ) :
    0 < mixedRadixProd b n := by
  unfold mixedRadixProd
  exact Finset.prod_pos fun i _ => by have := hb i; omega

theorem tendsto_mixedRadixProd {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) :
    Tendsto (mixedRadixProd b) atTop atTop := by
  have h2pow : ∀ n, 2 ^ n ≤ mixedRadixProd b n := by
    intro n
    induction n with
    | zero => simp [mixedRadixProd]
    | succ n ih =>
      rw [mixedRadixProd_succ, pow_succ]
      exact Nat.mul_le_mul ih (hb n)
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop B] with n hn
  exact hn.trans ((Nat.lt_two_pow_self (n := n)).le.trans (h2pow n))

private theorem mixedRadix_zero_run_floor (b : ℕ → ℕ) (x : ℝ) (n L : ℕ)
    (hrun : ∀ j < L, mixedRadixDigit b x (n + j) = 0) :
    ⌊(mixedRadixProd b (n + L) : ℝ) * x⌋ =
      ((∏ j ∈ Finset.range L, b (n + j) : ℕ) : ℤ) * ⌊(mixedRadixProd b n : ℝ) * x⌋ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hlast := hrun L (Nat.lt_succ_self L)
    unfold mixedRadixDigit at hlast
    have hprev := ih fun j hj => hrun j (Nat.lt_succ_of_lt hj)
    have hstep : ⌊(mixedRadixProd b (n + L + 1) : ℝ) * x⌋ =
        (b (n + L) : ℤ) * ⌊(mixedRadixProd b (n + L) : ℝ) * x⌋ := by omega
    rw [← Nat.add_assoc, hstep, hprev, Finset.prod_range_succ, Nat.cast_mul]
    ring

private theorem mixedRadix_top_run_floor (b : ℕ → ℕ) (x : ℝ) (n L : ℕ)
    (hrun : ∀ j < L, mixedRadixDigit b x (n + j) = (b (n + j) : ℤ) - 1) :
    ⌊(mixedRadixProd b (n + L) : ℝ) * x⌋ + 1 =
      ((∏ j ∈ Finset.range L, b (n + j) : ℕ) : ℤ) * (⌊(mixedRadixProd b n : ℝ) * x⌋ + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hlast := hrun L (Nat.lt_succ_self L)
    unfold mixedRadixDigit at hlast
    have hprev := ih fun j hj => hrun j (Nat.lt_succ_of_lt hj)
    have hstep : ⌊(mixedRadixProd b (n + L + 1) : ℝ) * x⌋ + 1 =
        (b (n + L) : ℤ) * (⌊(mixedRadixProd b (n + L) : ℝ) * x⌋ + 1) := by
      linear_combination hlast
    rw [← Nat.add_assoc, hstep, hprev, Finset.prod_range_succ, Nat.cast_mul]
    ring

theorem mixedRadix_run_approx {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) (x : ℝ) (n L : ℕ)
    (hrun : (∀ j < L, mixedRadixDigit b x (n + j) = 0) ∨
            (∀ j < L, mixedRadixDigit b x (n + j) = (b (n + j) : ℤ) - 1)) :
    ∃ p : ℤ, |x - (p : ℝ) / (mixedRadixProd b n : ℝ)| ≤ 1 / (mixedRadixProd b (n + L) : ℝ) := by
  have hQnpos : (0 : ℝ) < mixedRadixProd b n := by exact_mod_cast mixedRadixProd_pos hb n
  have hQpos : (0 : ℝ) < mixedRadixProd b (n + L) := by exact_mod_cast mixedRadixProd_pos hb (n + L)
  have hprod : (mixedRadixProd b (n + L) : ℝ) =
      (mixedRadixProd b n : ℝ) * ((∏ j ∈ Finset.range L, b (n + j) : ℕ) : ℝ) := by
    exact_mod_cast mixedRadixProd_add b n L
  rcases hrun with hzero | htop
  · refine ⟨⌊(mixedRadixProd b n : ℝ) * x⌋, ?_⟩
    have hfl : (⌊(mixedRadixProd b (n + L) : ℝ) * x⌋ : ℝ) =
        ((∏ j ∈ Finset.range L, b (n + j) : ℕ) : ℝ) * (⌊(mixedRadixProd b n : ℝ) * x⌋ : ℝ) := by
      exact_mod_cast mixedRadix_zero_run_floor b x n L hzero
    have hlo := Int.floor_le ((mixedRadixProd b (n + L) : ℝ) * x)
    have hhi := Int.lt_floor_add_one ((mixedRadixProd b (n + L) : ℝ) * x)
    have hmul : (mixedRadixProd b (n + L) : ℝ) *
        (x - (⌊(mixedRadixProd b n : ℝ) * x⌋ : ℝ) / (mixedRadixProd b n : ℝ)) =
        (mixedRadixProd b (n + L) : ℝ) * x - (⌊(mixedRadixProd b (n + L) : ℝ) * x⌋ : ℝ) := by
      rw [mul_sub, hfl, hprod]
      field_simp [hQnpos.ne']
    rw [le_div_iff₀ hQpos, mul_comm, ← abs_of_pos hQpos, ← abs_mul, hmul, abs_le]
    constructor <;> linarith
  · refine ⟨⌊(mixedRadixProd b n : ℝ) * x⌋ + 1, ?_⟩
    have hfl : (⌊(mixedRadixProd b (n + L) : ℝ) * x⌋ : ℝ) + 1 =
        ((∏ j ∈ Finset.range L, b (n + j) : ℕ) : ℝ) *
          ((⌊(mixedRadixProd b n : ℝ) * x⌋ : ℝ) + 1) := by
      exact_mod_cast mixedRadix_top_run_floor b x n L htop
    have hlo := Int.floor_le ((mixedRadixProd b (n + L) : ℝ) * x)
    have hhi := Int.lt_floor_add_one ((mixedRadixProd b (n + L) : ℝ) * x)
    have hmul : (mixedRadixProd b (n + L) : ℝ) *
        (x - ((⌊(mixedRadixProd b n : ℝ) * x⌋ + 1 : ℤ) : ℝ) / (mixedRadixProd b n : ℝ)) =
        (mixedRadixProd b (n + L) : ℝ) * x - ((⌊(mixedRadixProd b (n + L) : ℝ) * x⌋ : ℝ) + 1) := by
      rw [mul_sub, Int.cast_add, Int.cast_one, hfl, hprod]
      field_simp [hQnpos.ne']
    rw [le_div_iff₀ hQpos, mul_comm, ← abs_of_pos hQpos, ← abs_mul, hmul, abs_le]
    constructor <;> linarith

theorem unboundedMixedRadixRunBound_of_finitePrime {x : ℝ} (hx : FinitePrimeLowerBound x) :
    UnboundedMixedRadixRunBound x := by
  intro b hb S hco ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hν : 1 + δ < 1 + ε := by
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  obtain ⟨Q, hQ⟩ := hx S δ (1 + ε) hδpos.le hδ1 hν
  have hco_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (cofactorPart S (mixedRadixProd b n) : ℝ) /
        Real.log (mixedRadixProd b n : ℝ) ≤ δ :=
    hco.eventually (Iic_mem_nhds (by simpa using hδpos))
  filter_upwards [hco_ev, (tendsto_mixedRadixProd hb).eventually_ge_atTop (max Q 2)] with n hcn hQn
  intro L hrun
  set Qn := mixedRadixProd b n
  set QnL := mixedRadixProd b (n + L)
  have hQnQ : Q ≤ Qn := le_trans (le_max_left _ _) hQn
  have hQn2 : 2 ≤ Qn := le_trans (le_max_right _ _) hQn
  have hQnpos : (0 : ℝ) < Qn := by exact_mod_cast (by omega : 0 < Qn)
  have hQnLpos : (0 : ℝ) < QnL := by exact_mod_cast mixedRadixProd_pos hb (n + L)
  have hlogQn : 0 < Real.log (Qn : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Qn))
  have hcpos : (0 : ℝ) < cofactorPart S Qn := by
    exact_mod_cast cofactorPart_pos S (by omega : 0 < Qn)
  have hcoQn : (cofactorPart S Qn : ℝ) ≤ (Qn : ℝ) ^ δ := by
    have hlogc : Real.log (cofactorPart S Qn : ℝ) ≤ δ * Real.log (Qn : ℝ) :=
      (div_le_iff₀ hlogQn).mp hcn
    rw [Real.rpow_def_of_pos hQnpos]
    calc (cofactorPart S Qn : ℝ) = Real.exp (Real.log (cofactorPart S Qn : ℝ)) :=
          (Real.exp_log hcpos).symm
      _ ≤ Real.exp (Real.log (Qn : ℝ) * δ) := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨p, hp⟩ := mixedRadix_run_approx hb x n L hrun
  have hlow := hQ Qn hQnQ hcoQn p
  have hlt : (Qn : ℝ) ^ (-(1 + ε)) < 1 / (QnL : ℝ) := hlow.trans_le hp
  have hlt' : (QnL : ℝ) < (Qn : ℝ) ^ (1 + ε) := by
    rw [one_div, Real.rpow_neg hQnpos.le] at hlt
    exact (inv_lt_inv₀ (Real.rpow_pos_of_pos hQnpos (1 + ε)) hQnLpos).mp hlt
  have hloglt : Real.log (QnL : ℝ) < (1 + ε) * Real.log (Qn : ℝ) := by
    have h := Real.log_lt_log hQnLpos hlt'
    rwa [Real.log_rpow hQnpos] at h
  rw [Real.log_div hQnLpos.ne' hQnpos.ne']
  linarith

end ArctanPartlySmooth
