# Review guide: Inapproximability Does Not Force Ω(t/ε) Matrix-Vector Products for Relative-Error Spectral Sums

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-23-000089](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000089&version=1)
- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25545176](https://doi.org/10.5281/zenodo.25545176)
- **Source problem:** [arXiv:2602.04842](https://arxiv.org/abs/2602.04842)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 112 | `d6801b483922d579228719e319b6f9bb0da4f5f716966d4a081677ac7517f45c` |
| [`comparator.json`](comparator.json) | 15 | `d48ba506ac78fdb3a68762022c185da9d139967dd09f58f21b7574fcf89fc153` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `DerezinskiEpperlyMeyer2602.main_target`
- **Exported answer/definition(s):** `DerezinskiEpperlyMeyer2602.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bornology.Basic

@[expose] public section

/-! # Relative-error `Ω(t/ε)` matvec lower bound for `tr(f(A))`

Source: M. Dereziński, E. N. Epperly, R. A. Meyer, *The matrix-vector complexity of `Ax = b`*,
COLT 2026, `arXiv:2602.04842`, §4 (Conclusion), last open question, building on
Appendix A, Theorem A.1 (`thm:black-box-matvec-lower-bound-generic`):

> Is it possible to show a `Ω(t/ε)` lower bound for computing `tr(f(A))` to relative error `ε`
> if `f` is inapproximable up to degree `t`?

The truth value is open in the paper, so the target is `if answer then P else ¬ P`.

Notation dictionary:
* `S : Set ℝ` bounded; `f : ℝ → ℝ` (only its values on `S` matter), `f ≥ 0` on `S`;
  `M = sup_{λ ∈ S} f(λ) = max_{λ ∈ S} |f(λ)| > 0` (given as `IsLUB (f '' S) M`).
* `(t, α)`-inapproximable: every real polynomial `p` with `deg p ≤ t` has
  `sup_{λ ∈ S} |p(λ) - f(λ)| ≥ α · M` (`IsInapproximable`).
* For a symmetric `A ∈ ℝ^{n×n}` with eigenvalues `λ_i ∈ S`,
  `tr(f(A)) = ∑_i f(λ_i)` (`traceFun`).
* A deterministic adaptive matrix-vector algorithm (`MatVecAlgorithm`) picks its next query
  from the list of all previous responses, and after `q` queries outputs a real number computed
  from the full transcript (`run`). A randomized algorithm is a measurable family
  `ω ↦ alg ω` over a probability space `(Ω, μ)`, i.e. a random seed plus a deterministic
  algorithm (unrestricted computation between queries).
* `SolvesRelTrace`: for every symmetric `A` with spectrum in `S`, the output `T̃` satisfies
  `|T̃ - tr(f(A))| ≤ ε · tr(f(A))` with probability `≥ 2/3`.
* `P`: there is a constant `c > 0` (allowed to depend on `α` only) such that for every
  bounded `S`, every `t ≥ 1`, `ε ∈ (0, 1/2)`, and every nonnegative `(t, α)`-inapproximable `f`
  on `S`, for all sufficiently large `n`, every such randomized algorithm uses
  `q ≥ c · t / ε` matvecs.
-/

namespace DerezinskiEpperlyMeyer2602

open MeasureTheory

/-- `f` is `(t, α)`-inapproximable on `S` relative to `M = max_{λ ∈ S} |f(λ)|`: for every real
polynomial `p` of degree at most `t`, `sup_{λ ∈ S} |p(λ) - f(λ)| ≥ α · M`
(stated as: every `β < α · M` is exceeded by `|p(λ) - f(λ)|` at some `λ ∈ S`). -/
def IsInapproximable (S : Set ℝ) (f : ℝ → ℝ) (t : ℕ) (α M : ℝ) : Prop :=
  ∀ p : Polynomial ℝ, p.natDegree ≤ t →
    ∀ β : ℝ, β < α * M → ∃ x ∈ S, β < |p.eval x - f x|

/-- A deterministic adaptive matrix-vector query algorithm on `ℝ^n`: `query h` is the next
query vector given the list `h` of all previous responses `A v_1, …, A v_k`, and `output h` is
the final estimate computed from the full transcript. -/
structure MatVecAlgorithm (n : ℕ) where
  /-- Next query vector as a function of all previous responses. -/
  query : List (Fin n → ℝ) → (Fin n → ℝ)
  /-- Final scalar estimate as a function of all responses. -/
  output : List (Fin n → ℝ) → ℝ

/-- The list of the first `k` responses `[A v_1, …, A v_k]` of `alg` run against `A`, where
`v_{j+1} = alg.query [A v_1, …, A v_j]`. -/
def responses {n : ℕ} (alg : MatVecAlgorithm n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → List (Fin n → ℝ)
  | 0 => []
  | k + 1 => responses alg A k ++ [A.mulVec (alg.query (responses alg A k))]

/-- The output of `alg` against `A` after exactly `q` matrix-vector products. -/
def run {n : ℕ} (alg : MatVecAlgorithm n) (A : Matrix (Fin n) (Fin n) ℝ) (q : ℕ) : ℝ :=
  alg.output (responses alg A q)

/-- The spectral sum `tr(f(A)) = ∑_i f(λ_i(A))` of a symmetric (Hermitian) real matrix. -/
noncomputable def traceFun {n : ℕ} (f : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) : ℝ :=
  ∑ i, f (hA.eigenvalues i)

/-- The randomized algorithm `alg` (seed `ω ∼ μ`) using `q` matvecs estimates `tr(f(A))` to
relative error `ε` with probability at least `2/3`, for every symmetric `A ∈ ℝ^{n×n}` whose
eigenvalues lie in `S`; its output is required to be a measurable function of the seed. -/
def SolvesRelTrace {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (alg : Ω → MatVecAlgorithm n) (q : ℕ) (S : Set ℝ) (f : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian), (∀ i, hA.eigenvalues i ∈ S) →
    Measurable (fun ω => run (alg ω) A q) ∧
    (2 / 3 : ENNReal) ≤
      μ {ω | |run (alg ω) A q - traceFun f A hA| ≤ ε * traceFun f A hA}

/-- The conjectured relative-error lower bound: for each `α ∈ (0,1)` there is `c > 0` such that
for every bounded `S`, `t ≥ 1`, `ε ∈ (0, 1/2)` and nonnegative `(t, α)`-inapproximable `f` on `S`
(with `M = sup_S f > 0`), for all sufficiently large `n`, every randomized adaptive
matrix-vector algorithm achieving relative error `ε` w.p. `≥ 2/3` uses `q ≥ c · t / ε` matvecs. -/
def RelErrorLowerBound : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ c : ℝ, 0 < c ∧
    ∀ (S : Set ℝ), Bornology.IsBounded S →
    ∀ (t : ℕ), 1 ≤ t →
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
    ∀ (f : ℝ → ℝ) (M : ℝ), (∀ x ∈ S, 0 ≤ f x) → IsLUB (f '' S) M → 0 < M →
      IsInapproximable S f t α M →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
        ∀ (alg : Ω → MatVecAlgorithm n) (q : ℕ),
          SolvesRelTrace μ alg q S f ε → c * (t : ℝ) / ε ≤ (q : ℝ)

/-- Whether the relative-error `Ω(t/ε)` lower bound `RelErrorLowerBound` holds. -/
def answer : Bool := sorry

/-- Main target (`arXiv:2602.04842`, §4): decide the relative-error `Ω(t/ε)` lower bound for
spectral-sum estimation of `(t, α)`-inapproximable functions. -/
theorem main_target : if answer then RelErrorLowerBound else ¬ RelErrorLowerBound := by
  sorry

end DerezinskiEpperlyMeyer2602
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Lean formalizes Part I of the Research Note (Sections 2–3, Theorem 1.1) and proves DerezinskiEpperlyMeyer2602.main_target : ¬ RelErrorLowerBound (answer := false): for α = 15/32 no constant c > 0 admits, for all bounded S, t ≥ 1, ε in (0,1/2), nonnegative (t, α)-inapproximable f on S, and all sufficiently large n, a lower bound c·t/ε on the matvec count of every randomized adaptive algorithm achieving relative error ε with probability ≥ 2/3. The witness is (S_t, f_t) with the two-stage algorithm. Sections 4–5 (the operator-monotone cone on [0,1] and the lower bounds) are not formalized, and the second inequality of (1.4) appears only in instantiated form. Independently checked with Lake and Comparator (–paranoid) using only the standard axioms.
- **Mechanization boundary:** Lean (standard axioms only) formalizes Part I: (t, 15/32)-inapproximability of f_t on S_t (Lemma 2.1, Theorem 1.1(a)), the Gaussian rank identity (3.1), correctness of the two-stage algorithm for every n (Theorem 3.1), the cost bound Q(t, ε) < 2√(6(t+1))/ε + t + 2, for every c > 0 a choice of (t, ε) with Q(t, ε) < c·t/ε, and the formal disproof DerezinskiEpperlyMeyer2602.main_target : ¬ RelErrorLowerBound. The general second inequality Q(t, ε) ≤ (4√3/√t + 3ε)·t/ε of (1.4) is checked only in this instantiated form, and the exact minimax equality of Proposition 2.2 is used only through its lower-bound half. Sections 4 and 5 (the operator-monotone cone on [0,1], Theorems 1.2 and 4.1–4.5, and the lower bounds of Theorem 1.3 and Section 5) are proved in prose and numerically audited, not mechanized in Lean.
- **Statement divergences from source paper:** (1) The Lean model always issues the Stage-2 queries (exactly K + m(t+1) matvecs) and ignores their responses when rank(AG) < K; the paper runs Stage 2 only when rank(AG) = K. The worst-case count Q(t, ε) = K + m(t+1) is identical. (2) Lean evaluates p_{t+1}(A) z_j from the Krylov responses A z_j, ..., A^{t+1} z_j using the monomial coefficients of p_{t+1}; the paper uses the factored recursion w_i = w_{i-1} - λ_i^{-1} A w_{i-1}. Both use t+1 matvecs per probe and compute the same vector. (3) DerezinskiEpperlyMeyer2602.theorem1 exports the inapproximability lower bound with α = 15/32 (Theorem 1.1(a)); it does not export the exact minimax equality min max |p − f_t| = E_t of Proposition 2.2, although the attaining polynomial q* is constructed inside its proof. (4) DerezinskiEpperlyMeyer2602.queryBudget_lt exports only the first inequality Q(t, ε) < 2√(6(t+1))/ε + t + 2 of (1.4); the second inequality and the choice ε = min(c/6, 1/4), t > 192/c² are folded into DerezinskiEpperlyMeyer2602.exists_params_budget_lt. (5) discNode t i is 0-indexed (i = 0, ..., t), whereas the paper writes λ_i for i = 1, ..., t+1. (6) Lean states inapproximability with sup over S relative to the least upper bound M of f on S (M = 1 here), which agrees with the paper's formulation on the finite set S_t, and requires the algorithm's output to be measurable in the seed, which the paper's algorithm satisfies.

## 3. Proof architecture and module map

Setup.lean fixes δ, the Chebyshev nodes, S_t, f_t, p_{t+1}, K, and m. ChebBound.lean and Inapprox.lean prove Lemma 2.1 and the equioscillation argument for (t, 15/32)-inapproximability. GaussRank.lean proves rank(AG) = min(rank A, K) almost surely. SpectralProj.lean shows p_{t+1}(A) = f_t(A) is a projection of rank tr f_t(A); Hutchinson.lean gives the chi-square variance and Chebyshev tail; RankMeas.lean handles measurability. Algorithm.lean and Theorem2.lean define the two-stage algorithm and prove the relative-error guarantee for every n. Cost.lean proves K + m(t+1) < 2√(6(t+1))/ε + t + 2 and picks (t, ε) beating any c·t/ε. Solution.lean combines these into main_target. Sections 4–5 of the Research Note (prose only): exact minimax errors on [0,1] via Chebyshev's classical formula, multiplicative Chebyshev approximants over the Loewner–Stieltjes cone, a two-pass Rayleigh–Ritz sketch with multilevel Chebyshev Hutchinson, and lower bounds via an adaptive-to-Wishart reduction, Wishart/GOE and Gaussian KL comparisons, and moment-matched spectra.

Total Lean source: **13 modules** (**2,226 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Algorithm.lean`](Algorithm.lean) | 208 | Algorithm: the two-stage `O(√t/ε + t)` adaptive algorithm on `S_t^disc` (Part I, Theorem 2) — `DiscSeed` (L40), `discMeasure` (L44), `discAlg` (L48), `discResp` (L67), `responses_length` (L75), `responses_getD` (L87), +1 more |
| [`Basic.lean`](Basic.lean) | 82 | Basic: the problem's definitions (verbatim from the challenge statement) — `IsInapproximable` (L27), `MatVecAlgorithm` (L34), `responses` (L42), `run` (L48), `traceFun` (L52), `SolvesRelTrace` (L59), +1 more |
| [`Challenge.lean`](Challenge.lean) | 112 | Relative-error `Ω(t/ε)` matvec lower bound for `tr(f(A))` — `IsInapproximable` (L49), `MatVecAlgorithm` (L56), `responses` (L64), `run` (L70), `traceFun` (L74), `SolvesRelTrace` (L81), +3 more |
| [`ChebBound.lean`](ChebBound.lean) | 179 | ChebBound: closed form and sharp bound for `T_t(z_0)` (Part I, Lemma 1.1) — `lemma1_1` (L97) |
| [`Cost.lean`](Cost.lean) | 112 | Cost: the matvec budget `K + m(t+1) = O(√t/ε + t)` (Part I, Theorem 2) — `sketchSize_pos` (L18), `sketchSize_ge` (L22), `probeCount_pos` (L26), `probeCount_ge` (L31), `queryBudget_lt` (L37), `exists_params_budget_lt` (L71) |
| [`GaussRank.lean`](GaussRank.lean) | 301 | GaussRank: exact Gaussian sketch rank recovery (Part I, Lemma 2.1) — `lemma2_1` (L253) |
| [`Hutchinson.lean`](Hutchinson.lean) | 411 | Hutchinson: Chebyshev tail of the Gaussian Girard–Hutchinson estimator (Part I, Theorem 2) — `hutchEstimate` (L26), `continuous_hutchEstimate` (L30), `hutch_tail` (L351) |
| [`Inapprox.lean`](Inapprox.lean) | 297 | Inapprox: exact `(t, 15/32)`-inapproximability on `S_t^disc` (Part I, §1) — `discDelta_pos` (L25), `discDelta_le` (L30), `discNode_mem_Icc` (L38), `discNode_strictMonoOn` (L47), `discSet_bounded` (L73), `discFun_nonneg` (L83), +3 more |
| [`RankMeas.lean`](RankMeas.lean) | 93 | RankMeas: measurability of the rank of a sketch — `measurable_rank_cols` (L80) |
| [`Setup.lean`](Setup.lean) | 71 | Setup: the finite spectral set `S_t^disc`, the step function `f_t`, and the parameters — `discDelta` (L38), `discNode` (L42), `discSet` (L46), `discFun` (L49), `discPoly` (L52), `sketchSize` (L56), +3 more |
| [`Solution.lean`](Solution.lean) | 50 | Solution: disproof of the relative-error `Ω(t/ε)` matvec lower bound for `tr(f(A))` — `answer` (L35), `main_target` (L39) |
| [`SpectralProj.lean`](SpectralProj.lean) | 152 | SpectralProj: `p_{t+1}(A) = f_t(A)` is the orthogonal projection onto `range A` — `discPoly_eval_of_mem` (L24), `discPoly_coeff_zero` (L38), `discPoly_natDegree_le` (L43), `rank_eq_traceFun` (L60), `discProj_isHermitian` (L102), `discProj_mul_self` (L110), +1 more |
| [`Theorem2.lean`](Theorem2.lean) | 158 | Theorem2: correctness of the two-stage algorithm (Part I, Theorem 2) — `measurable_run` (L23), `theorem2` (L51) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=13 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Palomar Registry:** Independently verified and registered as [`PALOMAR-2026-12-23-000089`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000089&version=1).
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms DerezinskiEpperlyMeyer2602.main_target'
```
