# `arctan-partly-smooth`

**Denominator Ridout and partly smooth approximation for imaginary-quadratic angles, verified in Lean 4**

**Mick Darling, Dollhouse Research**

## Mathematical Scope & Prior-Work Attribution

- For algebraic irrational targets, [Ridout's 1957 restricted-denominator theorem](https://doi.org/10.1112/S0025579300001182) and [1958 $p$-adic extension of Roth's theorem](https://doi.org/10.1112/S0025579300001339) provide the classical precedent.
- [Ryan Matthew Casper](https://github.com/Mattie/math/blob/main/preprints/The-irrationality-exponent-of-nonzero-rational-arctangents-is-2-October-7-2026/build/manuscript.md) and [Gregory V. Chudnovsky](https://arxiv.org/abs/2610.28079) (Corollary 4.3) give the unrestricted exponent `μ(arctan(r)) = 2` for nonzero rational `r`. [Yufei Bai](https://arxiv.org/abs/2608.19782) previously gave the upper bound 8.585166 for `arctan(1/2)`.
- [Yin-Kai Yu](https://hexagonmath.org/2612.00506v1) gives a two-sided Ridout bound for `π`, which transfers to `arctan(±1) = ±π/4`. [Mick Darling](https://github.com/DollhouseMCP/pi-same-base) treats partly smooth denominators for `π`, and [Shawn Krisman](https://hexagonmath.org/2612.00577v1) gives the denominator form for logarithms of positive rational numbers.
- Theorem 1 of [aiXiv:2612.02568](https://aixiv.online/abs/2612.02568) (7 December 2026, unrefereed, with no reported Lean formalization) gives an adelic bound for logarithms over number fields that appears to imply the normalized imaginary-quadratic denominator bounds below. Its Gaussian example with base `(3 + 4i)/5` (§8) is relevant to `arctan(1/2)`.
- **Contribution here:** an **independent Lean 4 formalization** (against Mathlib and the unmodified vendored complex moving-centre library) of denominator-form Ridout and sharp partly smooth Diophantine approximation for `arctan(1/2)` and rational arctangents `u · arctan(q) + v` (`q ∈ ℚ \ {0, ±1}`, `u ≠ 0`), proving:
  1. **Fixed-base partly smooth bound:** for `b ≥ 2`, `0 ≤ δ ≤ 1`, `ν > 1 + δ`, all sufficiently large `q = c b^n` with `1 ≤ c ≤ q^δ` and all `p ∈ ℤ` (including unreduced fractions) satisfy `|x - p/q| > q^(-ν)`.
  2. **Finite-prime partly smooth bound:** for every finite set `S`, `c_S(q) ≤ q^δ` implies `|x - p/q| > q^(-ν)` for all large `q` and all `p ∈ ℤ`.
  3. **Uniform denominator Ridout bound:** for every finite set `S` and `ε > 0`, `|x - p/q| > s_S(q) · q^(-(2 + ε))` for all large `q` and all `p ∈ ℤ`.
  4. **Corollaries & Sharpness:** combining the approximation lower bounds with elementary floor and Dirichlet sharpness arguments gives `μ_b(x) = 1` and `μ(x) = 2`. The partly smooth exponent is exactly `1 + δ` for `0 ≤ δ ≤ 1` in the fixed-base family and whenever `S` contains a prime in the finite-prime family. The formalization also gives convergent smooth content `s_S(q_k) = q_k^{o(1)}` and `v_ℓ(q_k) = o(log q_k)`, the uniform growing-period block bound `L < 2k + ε(n + k)` for all `k ≥ 1`, and unbounded mixed-radix run bounds under `log c_S(Q_n) = o(log Q_n)`.

For positive `q`, the smooth part `s_S(q)` is the product of the full prime powers in `q` whose primes belong to `S`, and `c_S(q) = q / s_S(q)`. Lean's `smoothPart` accepts any finite set of natural numbers and filters it to its prime elements. The proof of `DenominatorRidoutBound` gives a cutoff `Q ≥ 2` for each `S` and `ε > 0`. The definition quantifies over a natural cutoff `Q` without a separate lower-bound condition on that cutoff.

The paper writes `μ_b(x)` for Lean's `baseExponent b x` and defines the derived notation `v_b(x) := μ_b(x) - 1`. Thus `μ_b(x) = 1` gives `v_b(x) = 0`.

The four sharpness and exponent equalities are proved in `Corollaries.lean` by `fixedBaseExponent_eq`, `finitePrimeExponent_eq`, `baseExponent_eq_one`, and `irrationalityExponent_eq_two`. They apply to any real `x` satisfying `FinitePrimeLowerBound x`, with the respective base, prime-set, and `δ` hypotheses. The theorem `theorem1_arctan_partlySmooth` establishes that common hypothesis for every `x = u · arctan(q) + v` in scope. For `arctan(1/2)`, `Final.lean` instantiates all four as standalone declarations, and `Axioms.lean` audits them.

## Normalized imaginary-quadratic angles

Theorem 1 gives a denominator factor in relative projective height for one logarithm over a number field and appears to imply the normalized bounds below. Candidate 4B is an independent, machine-checked Lean 4 formalization that extends this repository's $d=1$ moving-centre proof for rational approximants to all integers $d\ge1$. [aiXiv:2612.02568, Theorem 1](https://aixiv.online/html/2612.02568v1#S1)

| Target $x$ | Exact input hypotheses in addition to $d\in\mathbb N$, $1\le d$ | Lean declarations |
| --- | --- | --- |
| $\arctan(q\sqrt d)/\sqrt d$ | $q\in\mathbb Q$, $q\ne0$, $q^2d\ne1$, $q^2d\ne3$, $3(q^2d)\ne1$ | `ridout_arctan_quadratic`, `finitePrime_arctan_quadratic`, `fixedBase_arctan_quadratic` |
| $\arccos(r)/\sqrt d$ | $r,t\in\mathbb Q$, $\lvert r\rvert<1$, $r\ne0$, $r^2\ne1/4$, $1-r^2=dt^2$ | `ridout_arccos_quadratic`, `finitePrime_arccos_quadratic`, `fixedBase_arccos_quadratic` |
| $\arcsin(r)/\sqrt d$ | $r,t\in\mathbb Q$, $\lvert r\rvert<1$, $r\ne0$, $r^2\ne1/4$, $1-r^2=dt^2$ | `ridout_arcsin_quadratic`, `finitePrime_arcsin_quadratic`, `fixedBase_arcsin_quadratic` |

The three Lean results use `DenominatorRidoutBound x`, `FinitePrimeLowerBound x`, and `FixedBaseLowerBound x b`. The fixed-base declaration takes $b\in\mathbb N$ with $2\le b$. The fixed-base and finite-prime results at $\delta=0$ give the pure base-power and pure $S$-smooth bounds. All bounds allow every integer numerator. The generic exponent, convergent, periodic-block, and mixed-radix corollaries apply to these targets with their existing hypotheses. In particular, every base $b\ge2$ has exponent $\mu_b(x)=1$ and the unrestricted exponent is $\mu(x)=2$. The partly smooth exponent is $1+\delta$ for $0\le\delta\le1$ on the fixed-base family and whenever $S$ contains a prime on the finite-prime family.

For $q=a/b$ with nonzero $a\in\mathbb Z$ and positive $b\in\mathbb N$, the torsion equalities are $b^2=da^2$, $b^2=3da^2$, and $3b^2=da^2$. The conjugate-ratio lemma uses those same equalities for signed nonzero $b$. Arccos uses the positive half-angle parameter $q=\lvert t\rvert/(1+r)$, with $dq^2=(1-r)/(1+r)$. Arcsin uses the tangent $r/(\sqrt d\,\lvert t\rvert)$. The three torsion squared sine values are $1/2$, $3/4$, and $1/4$, of which only $1/4$ occurs for rational $r$. For $a,k\in\mathbb Z$ and $b\in\mathbb N$ with $b>0$, $k>0$, $\lvert a/b\rvert<1$, and $b^2-a^2=dk^2$, `exp_two_mul_I_arcsin` checks the direct ratio $\exp(2i\arcsin(a/b))=(-a+k\sqrt{-d})/(a+k\sqrt{-d})$.

The excluded values include $\arctan(1)=\pi/4$ and the $d=3$ normalized angles $\pi/(3\sqrt3)$ and $\pi/(6\sqrt3)$ from $q=1$ and $q=1/3$. The input $r=-1$ is excluded by $\lvert r\rvert<1$ and would give the arccos normalization $\pi/\sqrt3$ for $d=3$. The same strict inequality excludes $r=1$, and the separate $r\ne0$ condition excludes zero. The controls include $d=2$ at $q=1$ and at $r=1/3$ with $t=2/3$, $d=3$ at $q=2$, $\arccos(3/4)/\sqrt 7$, and $\arccos(1/4)/\sqrt{15}$.

## Architecture

- `vendor/rational_log/` — Unmodified [rational-logarithm delivery](https://github.com/r52367950-max/rational-log-irrationality/tree/f8f03e21a68eada5e94390d1ea0692dba9a83b2b/lean-oai017/portable_project) (`OAI017ReviewDelivery` and `OAI.NumberTheory.PiExponent`), extending OpenAI's OAI017 interpolation library. The code uses Apache-2.0 and the upstream prose retains [CC BY 4.0](vendor/rational_log/LICENSE-DOCS.md). See the [vendored notice](vendor/rational_log/NOTICE).
- `ArctanPartlySmooth/Statements.lean` — Plain-Mathlib public definitions and statements (zero vendored imports).
- `ArctanPartlySmooth/Kernel.lean` — Partly smooth comparison kernel (`determinant_bounds_inconsistent` retaining `(1 - U) * meanRowWeight`).
- `ArctanPartlySmooth/ZsqrtdRing.lean` — Discreteness of `ℤ[√(-d)]` (`ℤ[i]` at `d = 1`), exact arctangent exponential identity, and the integer-trace test for imaginary-quadratic conjugate ratios.
- `ArctanPartlySmooth/Rows.lean` — Partly smooth row expansion over `ℤ[i]` (generalized to `ℤ[√(-d)]`), keeping `q_i^(a_i - β_i)` strictly in the row-label scalar.
- `ArctanPartlySmooth/Determinant.lean` — Pair-exponent `supported_power_dvd_det` over `ℤ[i]` + normalized arithmetic lower bound with exact row log return before rounding (`(θ + U)/w_*`).
- `ArctanPartlySmooth/Analytic.lean` — Analytic upper bound at exponent `ν` (not `ν + U`) via vendored `RationalLogOAI017` collision bounds.
- `ArctanPartlySmooth/Data.lean` & `ArctanPartlySmooth/Assembly.lean` — Parameter selection at `ν + U > 2` and moving-centre contradiction.
- `ArctanPartlySmooth/FinitePrimes.lean` — Finite-prime inflation, a short ε-net for uniform denominator Ridout, rational affine transfer, and Dirichlet sharpness.
- `ArctanPartlySmooth/Corollaries.lean` — `μ = 2`, `μ_b = 1`, convergent smooth content, uniform growing-period block bound `L < 2k + ε(n + k)`, and mixed-radix runs.
- `ArctanPartlySmooth/QuadraticAngles.lean` — Square-class-matched angles, the direct arcsine exponential identity, and the nine normalized denominator bounds.
- `ArctanPartlySmooth/Final.lean` — Flagship `arctan(1/2)` and `u · arctan(q) + v` endpoints.
- `Axioms.lean` & `Controls.lean` — Axiom hygiene check and positive/negative fidelity controls (`δ = 0`, `δ = 1`, explicit `2×2` cheap-label negative control over `ℤ[i]`, sharpness negative control).

## Methodology, Tooling, and Verification

Mick Darling set the research scope and theorem targets. For the original rational-arctangent formalization, Dollhouse multi-agent orchestration coordinated OpenAI Codex, Anthropic Claude, and Google Antigravity for parallel proof engineering, independent cross-family review, and verification auditing. Dollhouse expert ensembles bundled portable, modular personas and skills through DollhouseMCP. They included `diophantine-transcendence-referee` and `diophantine-restricted-base-audit` for the Diophantine arguments, `lean4-formalization-auditor` and `lean4-statement-and-axiom-audit` for Lean, and `research-claims-fact-checker` for research claims.

Before release, the adversarial Paper-to-Lean alignment ensemble `lean4-paper-alignment-redteam` audited the manuscript against the literal Lean 4 declarations.

The formal results rest on machine checking by the Lean 4 kernel with pinned Mathlib and the unmodified `vendor/rational_log` snapshot. The 21 declarations in the original audit depend only on `[propext, Classical.choice, Quot.sound]`. AI suggestions and reviews have no evidentiary role in establishing the theorems.

- **Original hosted Lean verification.** The reproducible hosted record uses the workflow committed at `8703c3e4c4dd8e3c04315186d63cbf7fdb04364d`. The run completed 9,800 Lake jobs, including all 11 project modules, and confirmed that all 21 audited declarations depend only on `[propext, Classical.choice, Quot.sound]`. The source guard and statement fidelity controls passed. [GitHub Actions run #48114402527](https://github.com/DollhouseMCP/arctan-partly-smooth/actions/runs/48114402527)
- **Original local external kernel replay.** The separate local replay record is archived outside the Git repository. It used `lean4export` (`076e8e57`) and Nanoda (`7aa17cf6`) and checked 115,921 declarations with zero errors. The export SHA-256 was `17cee96a031fb0e0a0b5fcf7b1765126e550723c997245f206ca2cac22211501`.

- **Candidate 4B (LOCAL).** The axiom audit found exactly `[propext, Classical.choice, Quot.sound]` for all 35 audited declarations. Independent Nanoda replay checked 116,088 declarations with zero errors. The local export SHA-256 was `ae726a7138f67dd73f4cdecb379d6192dbbeb390784b63c4d4bd9a42266fc8d7`. [Verification record](validation/candidate4b-lean4.txt)
- **Candidate 4B (HOSTED).** GitHub Actions passed the Lean build (9,801 jobs), axiom audit, fidelity controls, and forbidden-source-token guard. Nanoda replay was LOCAL only. [GitHub Actions run #48310238310](https://github.com/DollhouseMCP/arctan-partly-smooth/actions/runs/48310238310)

## Build & Verification

```sh
lake exe cache get
lake build ArctanPartlySmooth.Final
lake env lean Axioms.lean
lake env lean Controls.lean
```
