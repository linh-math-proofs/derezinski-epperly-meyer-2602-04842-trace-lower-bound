module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bornology.Basic

@[expose] public section
/-! # Basic: the problem's definitions (verbatim from the challenge statement)

Source: M. Dereziński, E. N. Epperly, R. A. Meyer, *The matrix-vector complexity of `Ax = b`*,
COLT 2026, `arXiv:2602.04842`, §4 (Conclusion), building on Appendix A, Theorem A.1.

This module restates, verbatim, the definitions of the challenge statement
(`IsInapproximable`, `MatVecAlgorithm`, `responses`, `run`, `traceFun`, `SolvesRelTrace`,
`RelErrorLowerBound`) so that every helper module of the disproof can refer to them.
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

end DerezinskiEpperlyMeyer2602
