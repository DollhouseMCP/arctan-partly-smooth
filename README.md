# `arctan-partly-smooth`

**Denominator Ridout and Partly Smooth Diophantine Approximation for Rational Arctangents (`arctan(1/2)` and `u · arctan(q) + v`), Verified in Lean 4**

> **Status:** Private working repository (Milestone 1: `arctan(1/2)` and rational arctangents `q ∈ ℚ \ {0, ±1}`). Do not publish until independent fidelity review is complete.

## Mathematical Scope & Prior-Work Attribution

- Unrestricted `μ(arctan(a/b)) = 2` is proved by Casper (Oct 7, 2026, Lean 4 verified) and Chudnovsky (`arXiv:2610.28079`), improving upon Bai (`arXiv:2608.19782`, `≤ 8.585166`).
- Denominator Ridout / partly smooth bounds for `π` and `log r` are proved by Yu (`Hexagon 2612.00506v1`, two-sided Ridout for `π`, covering `arctan(±1) = ±π/4`), Darling (`pi-same-base`, partly smooth for `π`), and Krisman (`Hexagon 2612.00577v1`, denominator Ridout for `log r`).
- The Dec 7, 2026 unrefereed, non-formalized preprint `aiXiv:2612.02568` (Theorem 1 and §8, including the base `(3 + 4i)/5`) states an adelic bound over `ℚ(i)` that implies the denominator-form Ridout bound for `arctan(1/2)` (and rational arctangents).
- **Contribution here:** an **independent Lean 4 formalization** (against Mathlib, zero modifications to the vendored complex moving-centre library) of denominator-form Ridout and sharp partly smooth Diophantine approximation for `arctan(1/2)` and rational arctangents `u · arctan(q) + v` (`q ∈ ℚ \ {0, ±1}`, `u ≠ 0`), proving:
  1. **Fixed-base partly smooth bound:** for `b ≥ 2`, `0 ≤ δ ≤ 1`, `ν > 1 + δ`, all sufficiently large `q = c b^n` with `1 ≤ c ≤ q^δ` and all `p ∈ ℤ` (including unreduced fractions) satisfy `|x - p/q| > q^(-ν)`.
  2. **Finite-prime partly smooth bound:** for every finite set `S`, `c_S(q) ≤ q^δ` implies `|x - p/q| > q^(-ν)` for all large `q` and all `p ∈ ℤ`.
  3. **Uniform denominator Ridout bound:** for every finite set `S` and `ε > 0`, `|x - p/q| > s_S(q) · q^(-(2 + ε))` for all large `q` and all `p ∈ ℤ`.
  4. **Corollaries & Sharpness:** combining the approximation lower bounds (`|x - p / b^n| > (b^n)^(-ν)` for every `ν > 1`, i.e. the upper bound `μ_b(x) ≤ 1`) with the separate elementary floor/Dirichlet sharpness inequalities yields exact equalities `μ_b(x) = 1` (`v_b(x) = 0`), `μ(x) = 2`, and exact partly smooth exponents `= 1 + δ` (`0 ≤ δ ≤ 1`), together with convergent smooth content `s_S(q_k) = q_k^{o(1)}` & `v_ℓ(q_k) = o(log q_k)`, uniform growing-period block bound `L < 2k + ε(n + k)` for all `k ≥ 1`, and unbounded mixed-radix run bounds under `log c_S(Q_n) = o(log Q_n)`.

## Architecture

- `vendor/rational_log/` — Unmodified upstream Apache-2.0 vendored library (`OAI017ReviewDelivery` + `OAI.NumberTheory.PiExponent`). Zero files modified.
- `ArctanPartlySmooth/Statements.lean` — Plain-Mathlib public definitions and statements (zero vendored imports).
- `ArctanPartlySmooth/Kernel.lean` — Partly smooth comparison kernel (`determinant_bounds_inconsistent` retaining `(1 - U) * meanRowWeight`).
- `ArctanPartlySmooth/ZsqrtdRing.lean` — Discreteness of `ℤ[√(-d)]` (`ℤ[i]` at `d = 1`), exact arctangent exponential identity, and elementary non-root-of-unity proof for `(b + a i)/(b - a i)` (`|a| ≠ |b|`).
- `ArctanPartlySmooth/Rows.lean` — Partly smooth row expansion over `ℤ[i]` (generalized to `ℤ[√(-d)]`), keeping `q_i^(a_i - β_i)` strictly in the row-label scalar.
- `ArctanPartlySmooth/Determinant.lean` — Pair-exponent `supported_power_dvd_det` over `ℤ[i]` + normalized arithmetic lower bound with exact row log return before rounding (`(θ + U)/w_*`).
- `ArctanPartlySmooth/Analytic.lean` — Analytic upper bound at exponent `ν` (not `ν + U`) via vendored `RationalLogOAI017` collision bounds.
- `ArctanPartlySmooth/Data.lean` & `ArctanPartlySmooth/Assembly.lean` — Parameter selection at `ν + U > 2` and moving-centre contradiction.
- `ArctanPartlySmooth/FinitePrimes.lean` — Finite-prime inflation, 15-line `ε`-net uniform denominator Ridout, rational affine transfer, and Dirichlet sharpness.
- `ArctanPartlySmooth/Corollaries.lean` — `μ = 2`, `μ_b = 1`, convergent smooth content, uniform growing-period block bound `L < 2k + ε(n + k)`, and mixed-radix runs.
- `ArctanPartlySmooth/Final.lean` — Flagship `arctan(1/2)` and `u · arctan(q) + v` endpoints.
- `Axioms.lean` & `Controls.lean` — Axiom hygiene check and positive/negative fidelity controls (`δ = 0`, `δ = 1`, explicit `2×2` cheap-label negative control over `ℤ[i]`, sharpness negative control).

## Build & Verification

```sh
lake exe cache get
lake build ArctanPartlySmooth.Final
lake env lean Axioms.lean
lake env lean Controls.lean
```
