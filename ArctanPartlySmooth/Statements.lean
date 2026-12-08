import Mathlib

/-!
# Public statements for Milestone 1: Denominator Ridout & Partly Smooth Approximation
# for `arctan(1/2)` and Rational Arctangents `arctan(q)` (`q ∈ ℚ \ {0, ±1}`)

All definitions and statements in this file use plain Mathlib primitives only
(`Real.arctan`, `Real.convergent`, `Nat.factorization`, `Nat.Prime`, `Int.floor`,
`Real.rpow`, `Filter.Tendsto`). Nothing in this file imports vendored proof libraries.

Scope note:
* Unrestricted `μ(arctan(a/b)) = 2` was already proved by Casper (Oct 7, 2026) and
  Chudnovsky (arXiv:2610.28079).
* The new contribution formalized here is the **fixed-prime / partly smooth / denominator-Ridout
  saving** (`ν > 1 + δ` for `c_S(q) ≤ q^δ`, and uniformly `|x - p/q| > s_S(q) q^{-(2+ε)}`),
  together with its continued-fraction and digit-expansion consequences.
-/

set_option autoImplicit false

open Filter
open scoped BigOperators Topology

namespace ArctanPartlySmooth

/-- The `S`-smooth part of `q`: `s_S(q) = ∏_{ℓ ∈ S, ℓ prime} ℓ^{v_ℓ(q)}`. -/
def smoothPart (S : Finset ℕ) (q : ℕ) : ℕ :=
  ∏ p ∈ S.filter Nat.Prime, p ^ q.factorization p

/-- The `S`-cofactor of `q`: `c_S(q) = q / s_S(q)`. -/
def cofactorPart (S : Finset ℕ) (q : ℕ) : ℕ :=
  q / smoothPart S q

/-- Fixed-base partly smooth lower bound for `x` at base `b`:
for `0 ≤ δ ≤ 1` and `ν > 1 + δ`, all sufficiently large `q = c * b^n` with `1 ≤ c ≤ q^δ`
and all `p : ℤ` (including unreduced fractions) satisfy `|x - p / q| > q ^ (-ν)`. -/
def FixedBaseLowerBound (x : ℝ) (b : ℕ) : Prop :=
  ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
    ∃ Q : ℕ, ∀ c n : ℕ, 1 ≤ c → Q ≤ c * b ^ n →
      (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ → ∀ p : ℤ,
        ((c * b ^ n : ℕ) : ℝ) ^ (-ν) < |x - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)|

/-- Finite-prime partly smooth lower bound for `x`:
for any finite set `S`, `0 ≤ δ ≤ 1`, and `ν > 1 + δ`, all sufficiently large `q` with
`c_S(q) ≤ q^δ` and all `p : ℤ` (including unreduced fractions) satisfy `|x - p / q| > q ^ (-ν)`. -/
def FinitePrimeLowerBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → (cofactorPart S q : ℝ) ≤ (q : ℝ) ^ δ → ∀ p : ℤ,
      (q : ℝ) ^ (-ν) < |x - (p : ℝ) / q|

/-- **Uniform denominator Ridout bound:** for every finite set `S` and `ε > 0`,
`|x - p / q| > s_S(q) * q ^ (-(2 + ε))` for all sufficiently large `q` and all `p : ℤ`. -/
def DenominatorRidoutBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / q|

/-- Classical irrationality exponent `μ(x)`. -/
noncomputable def irrationalityExponent (x : ℝ) : ℝ :=
  sSup {ν : ℝ | ∀ Q : ℕ, ∃ q : ℕ, ∃ p : ℤ,
    Q ≤ q ∧ |x - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν)}

/-- Base-`b` irrationality exponent `μ_b(x)` (`= 1 + v_b(x)` in Amou–Bugeaud notation). -/
noncomputable def baseExponent (b : ℕ) (x : ℝ) : ℝ :=
  sSup {ν : ℝ | ∃ᶠ n : ℕ in atTop, ∃ p : ℤ,
    |x - (p : ℝ) / (b : ℝ) ^ n| ≤ (b : ℝ) ^ (-(ν * n))}

/-- Fixed-base partly smooth exponent at base `b` and cofactor share `δ`. -/
noncomputable def fixedBaseExponent (x : ℝ) (b : ℕ) (δ : ℝ) : ℝ :=
  sSup {ν : ℝ | ∀ Q : ℕ, ∃ c n : ℕ, ∃ p : ℤ,
    1 ≤ c ∧ Q ≤ c * b ^ n ∧ (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ ∧
    |x - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)| ≤ ((c * b ^ n : ℕ) : ℝ) ^ (-ν)}

/-- Finite-prime partly smooth exponent at prime set `S` and cofactor share `δ`. -/
noncomputable def finitePrimeExponent (x : ℝ) (S : Finset ℕ) (δ : ℝ) : ℝ :=
  sSup {ν : ℝ | ∀ Q : ℕ, ∃ q : ℕ, ∃ p : ℤ,
    Q ≤ q ∧ (cofactorPart S q : ℝ) ≤ (q : ℝ) ^ δ ∧
    |x - (p : ℝ) / (q : ℝ)| ≤ (q : ℝ) ^ (-ν)}

/-- The `k`-th base-`b` fractional digit (0-indexed: `k = 0` is the first digit after the point):
`d_k = ⌊b^(k+1) x⌋ - b ⌊b^k x⌋ ∈ {0, …, b - 1}`. -/
noncomputable def baseDigit (b : ℕ) (x : ℝ) (k : ℕ) : ℤ :=
  ⌊(b : ℝ) ^ (k + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ k * x⌋

/-- Partial radix product `Q_n = ∏_{i < n} b_i`. -/
def mixedRadixProd (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, b i

/-- The `k`-th mixed-radix fractional digit (0-indexed, radix `b k`):
`d_k = ⌊Q_{k+1} x⌋ - b_k ⌊Q_k x⌋ ∈ {0, …, b_k - 1}`. -/
noncomputable def mixedRadixDigit (b : ℕ → ℕ) (x : ℝ) (k : ℕ) : ℤ :=
  ⌊(mixedRadixProd b (k + 1) : ℝ) * x⌋ - (b k : ℤ) * ⌊(mixedRadixProd b k : ℝ) * x⌋

/-- **Milestone 1 Flagship Statement (`arctan(1/2)`):**
Uniform denominator Ridout and finite-prime partly smooth bounds for `Real.arctan (1 / 2 : ℝ)`. -/
def StatementArctanHalf_ridout : Prop :=
  DenominatorRidoutBound (Real.arctan (1 / 2 : ℝ))

def StatementArctanHalf_partlySmooth : Prop :=
  FinitePrimeLowerBound (Real.arctan (1 / 2 : ℝ))

def StatementArctanHalf_fixedBase : Prop :=
  ∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound (Real.arctan (1 / 2 : ℝ)) b

/-- **Theorem 1 (Denominator Ridout for Rational Arctangents `u * arctan(q) + v`):**
For every rational `q ≠ 0` with `|q| ≠ 1`, every `u ∈ ℚ \ {0}`, and every `v ∈ ℚ`,
`x = u * arctan(q) + v` satisfies `DenominatorRidoutBound x` and `FinitePrimeLowerBound x`. -/
def StatementTheorem1_arctan_ridout : Prop :=
  ∀ q : ℚ, q ≠ 0 → |q| ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ,
    DenominatorRidoutBound ((u : ℝ) * Real.arctan (q : ℝ) + v)

def StatementTheorem1_arctan_partlySmooth : Prop :=
  ∀ q : ℚ, q ≠ 0 → |q| ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ,
    FinitePrimeLowerBound ((u : ℝ) * Real.arctan (q : ℝ) + v)

def StatementTheorem1_arctan_fixedBase : Prop :=
  ∀ q : ℚ, q ≠ 0 → |q| ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ, ∀ b : ℕ, 2 ≤ b →
    FixedBaseLowerBound ((u : ℝ) * Real.arctan (q : ℝ) + v) b

/-- **Corollary A (Convergent smooth content):** `s_S(q_k) = q_k^{o(1)}` and `v_ℓ(q_k) = o(log q_k)`. -/
def ConvergentSmoothContent (x : ℝ) : Prop :=
  (∀ S : Finset ℕ, Tendsto (fun k : ℕ =>
      Real.log (smoothPart S (Real.convergent x k).den : ℝ) /
        Real.log ((Real.convergent x k).den : ℝ)) atTop (𝓝 0)) ∧
  (∀ ℓ : ℕ, Nat.Prime ℓ → Tendsto (fun k : ℕ =>
      (((Real.convergent x k).den.factorization ℓ : ℕ) : ℝ) /
        Real.log ((Real.convergent x k).den : ℝ)) atTop (𝓝 0))

/-- **Corollary B (Uniform growing-period block bound):**
For every base `b ≥ 2` and `ε > 0`, there exists `N` such that for ALL `n, k : ℕ` with
`k ≥ 1` and `n + k ≥ N`, any `k`-periodic block of base-`b` digits starting at position `n`
has length `L < 2 * k + ε * (n + k)` (uniformly in `k`!). -/
def UniformPeriodicBlockBound (x : ℝ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n k L : ℕ, 1 ≤ k → N ≤ n + k →
      (∀ j : ℕ, j + k < L → baseDigit b x (n + j + k) = baseDigit b x (n + j)) →
      (L : ℝ) < 2 * (k : ℝ) + ε * ((n + k : ℕ) : ℝ)

/-- **Corollary C (Unbounded mixed-radix logarithmic run length).** -/
def UnboundedMixedRadixRunBound (x : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ), (∀ i, 2 ≤ b i) → ∀ S : Finset ℕ,
    Tendsto (fun n : ℕ =>
      Real.log (cofactorPart S (mixedRadixProd b n) : ℝ) /
        Real.log (mixedRadixProd b n : ℝ)) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ L : ℕ,
      ((∀ j < L, mixedRadixDigit b x (n + j) = 0) ∨
       (∀ j < L, mixedRadixDigit b x (n + j) = (b (n + j) : ℤ) - 1)) →
      Real.log ((mixedRadixProd b (n + L) : ℝ) / (mixedRadixProd b n : ℝ)) <
        ε * Real.log (mixedRadixProd b n : ℝ)

end ArctanPartlySmooth
