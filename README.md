# Inapproximability Does Not Force Ω(t/ε) Matrix-Vector Products for Relative-Error Spectral Sums

[![Palomar Verified (PALOMAR-2026-12-23-000089)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000089&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/derezinski-epperly-meyer-2602-04842-trace-lower-bound/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/derezinski-epperly-meyer-2602-04842-trace-lower-bound/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-23-000089](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000089&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25545176](https://doi.org/10.5281/zenodo.25545176)  
**Source Problem:** [arXiv:2602.04842](https://arxiv.org/abs/2602.04842)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000089&version=1)

## Quick Idea (Overview)

[![Research Overview (page 1)](OVERVIEW-1.png)](OVERVIEW.pdf)
[![Research Overview (page 2)](OVERVIEW-2.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/derezinski-epperly-meyer-2602-04842-trace-lower-bound/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/derezinski-epperly-meyer-2602-04842-trace-lower-bound/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25545176)

Dereziński, Epperly, and Meyer (COLT 2026, arXiv:2602.04842, Section 4) asked whether relative-error estimation of the spectral sum tr(f(A)) to accuracy ε requires Ω(t/ε) matrix-vector products whenever f is inapproximable by polynomials of degree t. We show that it does not. The Lean-checked disproof is a finite-spectrum counterexample: on a (t+2)-point subset of [0,1], a (t, 15/32)-inapproximable step function admits an estimator using O(√t/ε + t) products in every dimension, so no Ω(t/ε) lower bound holds for all (t, 15/32)-inapproximable functions; Lean verifies this disproof using only the standard axioms. The accompanying research note also proves, in prose and without Lean formalization, results on the interval [0,1] and matrix-vector query lower bounds: every function in a cone of operator-monotone functions, including x/(x+δ) and ln(1+x/δ) with δ = 1/(16t²), admits an estimator using O(√t/ε + t ln(1/ε)) products, although x/(x+δ) is inapproximable with α independent of t; for x/(x+δ) and x + x/(x+δ) the term t ln(1/ε) is necessary; inapproximability forces Ω(t) products at constant accuracy; and a continuous ramp comparable to x does force Ω(t/ε). In both the formalized and the prose upper bounds, part of the spectrum is handled with plain products of A, so that only a few probes pay the polynomial degree.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 13 Lean modules (2,226 lines total), including the 112-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (112 lines, SHA-256 `d6801b483922d579…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `DerezinskiEpperlyMeyer2602.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `DerezinskiEpperlyMeyer2602.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `DerezinskiEpperlyMeyer2602.IsInapproximable` | (t, α)-inapproximability, equation (1.1) |
| `DerezinskiEpperlyMeyer2602.MatVecAlgorithm` | Deterministic adaptive matrix-vector algorithm (queries depend on previous responses) |
| `DerezinskiEpperlyMeyer2602.SolvesRelTrace` | Relative-error guarantee (1.2) for all symmetric A with spectrum in S |
| `DerezinskiEpperlyMeyer2602.RelErrorLowerBound` | The conjectured Ω(t/ε) lower bound of Dereziński–Epperly–Meyer, Section 4 |
| `DerezinskiEpperlyMeyer2602.discDelta` | δ = 1/(16t²) |
| `DerezinskiEpperlyMeyer2602.discNode` | Chebyshev extremum λ_{i+1} of [δ, 1] (Lean index i = 0, ..., t) |
| `DerezinskiEpperlyMeyer2602.discSet` | S_t = {0, λ_1, ..., λ_{t+1}}, equation (1.3) |
| `DerezinskiEpperlyMeyer2602.discFun` | f_t = 1_{x ≥ δ}, equation (1.3) |
| `DerezinskiEpperlyMeyer2602.discPoly` | Interpolating polynomial p_{t+1}, equation (3.2) |
| `DerezinskiEpperlyMeyer2602.sketchSize` | Sketch size K, equation (3.3) |
| `DerezinskiEpperlyMeyer2602.probeCount` | Probe count m, equation (3.3) |
| `DerezinskiEpperlyMeyer2602.queryBudget` | Q(t, ε) = K + m(t+1), Theorem 3.1 |
| `DerezinskiEpperlyMeyer2602.lemma1_1` | Lemma 2.1 (1 < T_t(z_0) ≤ 17/15) |
| `DerezinskiEpperlyMeyer2602.theorem1` | Theorem 1.1(a): (t, 15/32)-inapproximability (lower-bound half of Proposition 2.2) |
| `DerezinskiEpperlyMeyer2602.lemma2_1` | Rank identity (3.1): rank(AG) = min(rank A, K) almost surely |
| `DerezinskiEpperlyMeyer2602.discMeasure` | Seed law of the two-stage algorithm (independent standard Gaussian sketch vectors and probes) |
| `DerezinskiEpperlyMeyer2602.discAlg` | The two-stage algorithm of Section 3 |
| `DerezinskiEpperlyMeyer2602.theorem2` | Theorem 3.1 / Theorem 1.1(b): relative-error guarantee for every n |
| `DerezinskiEpperlyMeyer2602.queryBudget_lt` | Cost bound Q(t, ε) < 2√(6(t+1))/ε + t + 2 (first inequality of (1.4)) |
| `DerezinskiEpperlyMeyer2602.exists_params_budget_lt` | Instantiated bound Q(t, ε) < c·t/ε at ε = min(c/6, 1/4), t > 192/c² (after Theorem 1.1) |
| `DerezinskiEpperlyMeyer2602.main_target` | Failure of every c·t/ε bound at α = 15/32 (statement after Theorem 1.1) |

**Scope:** Lean formalizes Part I of the Research Note (Sections 2–3, Theorem 1.1) and proves DerezinskiEpperlyMeyer2602.main_target : ¬ RelErrorLowerBound (answer := false): for α = 15/32 no constant c > 0 admits, for all bounded S, t ≥ 1, ε in (0,1/2), nonnegative (t, α)-inapproximable f on S, and all sufficiently large n, a lower bound c·t/ε on the matvec count of every randomized adaptive algorithm achieving relative error ε with probability ≥ 2/3. The witness is (S_t, f_t) with the two-stage algorithm. Sections 4–5 (the operator-monotone cone on [0,1] and the lower bounds) are not formalized, and the second inequality of (1.4) appears only in instantiated form. Independently checked with Lake and Comparator (–paranoid) using only the standard axioms.

**Mechanization boundary:** Lean (standard axioms only) formalizes Part I: (t, 15/32)-inapproximability of f_t on S_t (Lemma 2.1, Theorem 1.1(a)), the Gaussian rank identity (3.1), correctness of the two-stage algorithm for every n (Theorem 3.1), the cost bound Q(t, ε) < 2√(6(t+1))/ε + t + 2, for every c > 0 a choice of (t, ε) with Q(t, ε) < c·t/ε, and the formal disproof DerezinskiEpperlyMeyer2602.main_target : ¬ RelErrorLowerBound. The general second inequality Q(t, ε) ≤ (4√3/√t + 3ε)·t/ε of (1.4) is checked only in this instantiated form, and the exact minimax equality of Proposition 2.2 is used only through its lower-bound half. Sections 4 and 5 (the operator-monotone cone on [0,1], Theorems 1.2 and 4.1–4.5, and the lower bounds of Theorem 1.3 and Section 5) are proved in prose and numerically audited, not mechanized in Lean.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-23-000089`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000089&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=13 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `d6801b483922d579…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/derezinski-epperly-meyer-2602-04842-trace-lower-bound
cd derezinski-epperly-meyer-2602-04842-trace-lower-bound
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms DerezinskiEpperlyMeyer2602.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`Algorithm.lean`](Algorithm.lean), [`Basic.lean`](Basic.lean), [`ChebBound.lean`](ChebBound.lean), [`Cost.lean`](Cost.lean), [`GaussRank.lean`](GaussRank.lean), [`Hutchinson.lean`](Hutchinson.lean), +5 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_derezinski_epperly_meyer_2602_04842_trace_lower_bound,
  author       = {Linh V. H. Le},
  title        = {Inapproximability Does Not Force Ω(t/ε) Matrix-Vector Products for Relative-Error Spectral Sums},
  year         = {2026},
  doi          = {10.5281/zenodo.25545176},
  url          = {https://doi.org/10.5281/zenodo.25545176}
}
```
