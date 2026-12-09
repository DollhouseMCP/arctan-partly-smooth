# `arctan-partly-smooth`

**Denominator Ridout and Partly Smooth Diophantine Approximation for Rational Arctangents (`arctan(1/2)` and `u · arctan(q) + v`), Verified in Lean 4**

**Mick Darling, Dollhouse Research**

## Mathematical Scope & Prior-Work Attribution

- For algebraic irrational targets, [Ridout's 1957 restricted-denominator theorem](https://doi.org/10.1112/S0025579300001182) and [1958 $p$-adic extension of Roth's theorem](https://doi.org/10.1112/S0025579300001339) provide the classical precedent.
- [Ryan Matthew Casper](https://github.com/Mattie/math/blob/main/preprints/The-irrationality-exponent-of-nonzero-rational-arctangents-is-2-October-7-2026/build/manuscript.md) and [Gregory V. Chudnovsky](https://arxiv.org/abs/2610.28079) (Corollary 4.3) give the unrestricted exponent `μ(arctan(r)) = 2` for nonzero rational `r`. [Yufei Bai](https://arxiv.org/abs/2608.19782) previously gave the upper bound 8.585166 for `arctan(1/2)`.
- [Yin-Kai Yu](https://hexagonmath.org/2612.00506v1) gives a two-sided Ridout bound for `π`, which transfers to `arctan(±1) = ±π/4`. [Mick Darling](https://github.com/DollhouseMCP/pi-same-base) treats partly smooth denominators for `π`, and [Shawn Krisman](https://hexagonmath.org/2612.00577v1) gives the denominator form for logarithms of positive rational numbers.
- The [7 December 2026 aiXiv preprint](https://aixiv.online/abs/2612.02568) states a related adelic bound for logarithms over number fields (Theorem 1). Its Gaussian example with base `(3 + 4i)/5` (§8) is relevant to `arctan(1/2)`. The preprint reports that it has had no peer review or Lean formalization.
- **Contribution here:** an **independent Lean 4 formalization** (against Mathlib and the unmodified vendored complex moving-centre library) of denominator-form Ridout and sharp partly smooth Diophantine approximation for `arctan(1/2)` and rational arctangents `u · arctan(q) + v` (`q ∈ ℚ \ {0, ±1}`, `u ≠ 0`), proving:
  1. **Fixed-base partly smooth bound:** for `b ≥ 2`, `0 ≤ δ ≤ 1`, `ν > 1 + δ`, all sufficiently large `q = c b^n` with `1 ≤ c ≤ q^δ` and all `p ∈ ℤ` (including unreduced fractions) satisfy `|x - p/q| > q^(-ν)`.
  2. **Finite-prime partly smooth bound:** for every finite set `S`, `c_S(q) ≤ q^δ` implies `|x - p/q| > q^(-ν)` for all large `q` and all `p ∈ ℤ`.
  3. **Uniform denominator Ridout bound:** for every finite set `S` and `ε > 0`, `|x - p/q| > s_S(q) · q^(-(2 + ε))` for all large `q` and all `p ∈ ℤ`.
  4. **Corollaries & Sharpness:** combining the approximation lower bounds (`|x - p / b^n| > (b^n)^(-ν)` for every `ν > 1`, i.e. the upper bound `μ_b(x) ≤ 1`) with the separate elementary floor/Dirichlet sharpness inequalities yields exact equalities `μ_b(x) = 1` (`v_b(x) = 0`), `μ(x) = 2`, and exact partly smooth exponents `= 1 + δ` (`0 ≤ δ ≤ 1`), together with convergent smooth content `s_S(q_k) = q_k^{o(1)}` & `v_ℓ(q_k) = o(log q_k)`, uniform growing-period block bound `L < 2k + ε(n + k)` for all `k ≥ 1`, and unbounded mixed-radix run bounds under `log c_S(Q_n) = o(log Q_n)`.

## Architecture

- `vendor/rational_log/` — Unmodified [rational-logarithm delivery](https://github.com/r52367950-max/rational-log-irrationality/tree/f8f03e21a68eada5e94390d1ea0692dba9a83b2b/lean-oai017/portable_project) (`OAI017ReviewDelivery` and `OAI.NumberTheory.PiExponent`), extending OpenAI's OAI017 interpolation library. The code uses Apache-2.0 and the upstream prose retains [CC BY 4.0](vendor/rational_log/LICENSE-DOCS.md). See the [vendored notice](vendor/rational_log/NOTICE).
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

## Methodology, Tooling, and Verification

Mick Darling set the research scope and theorem targets. Dollhouse multi-agent orchestration coordinated OpenAI Codex, Anthropic Claude, and Google Antigravity for parallel proof engineering, independent cross-family review, and verification auditing. Dollhouse expert ensembles bundled portable, modular personas and skills through DollhouseMCP. They included `diophantine-transcendence-referee` and `diophantine-restricted-base-audit` for the Diophantine arguments, `lean4-formalization-auditor` and `lean4-statement-and-axiom-audit` for Lean, and `research-claims-fact-checker` for research claims.

The formal results rest on machine checking by the Lean 4 kernel with pinned Mathlib and the unmodified `vendor/rational_log` snapshot. The 21 audited declarations depend only on `[propext, Classical.choice, Quot.sound]`. AI suggestions and reviews have no evidentiary role in establishing the theorems.

- **Hosted Lean verification.** [GitHub Actions run #48114402527](https://github.com/DollhouseMCP/arctan-partly-smooth/actions/runs/48114402527) passed at `8703c3e4c4dd8e3c04315186d63cbf7fdb04364d`. It built all 11 project modules and passed the axiom audit, source guard, and statement fidelity controls.
- **Local external kernel replay.** The paper records a separate local export using `lean4export` (`076e8e57`) and replay using Nanoda (`7aa17cf6`). The recorded replay checked 115,921 declarations with zero errors. The paper gives the export SHA-256.

## Build & Verification

```sh
lake exe cache get
lake build ArctanPartlySmooth.Final
lake env lean Axioms.lean
lake env lean Controls.lean
```
