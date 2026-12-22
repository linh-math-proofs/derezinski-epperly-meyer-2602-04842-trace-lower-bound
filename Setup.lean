module

public import Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! # Setup: the finite spectral set `S_t^disc`, the step function `f_t`, and the parameters

Part I of the disproof (finite-spectrum counterexample). For an integer `t ≥ 1` put
`δ = 1/(16 t²)` and let `λ_1 = δ < λ_2 < ⋯ < λ_{t+1} = 1` be the `t + 1` Chebyshev extrema
on `[δ, 1]`,
`λ_{i+1} = (1 + δ - (1 - δ) cos(i π / t)) / 2` for `i = 0, …, t`.
The spectral set is `S_t^disc = {0, λ_1, …, λ_{t+1}}` and the target function is the step
`f_t(x) = 1_{x ≥ δ}`, so `tr f_t(A) = rank A` whenever the spectrum of `A` lies in `S_t^disc`.

The degree-`(t+1)` polynomial `p_{t+1}(x) = 1 - ∏_{i=1}^{t+1} (1 - x/λ_i)` interpolates `f_t`
on `S_t^disc`, so `p_{t+1}(A) = f_t(A)` is the orthogonal projection onto the range of `A`.

The algorithm parameters of Theorem 2 are
`K = ⌈√(6(t+1))/ε⌉` (Gaussian sketch size), `m = ⌈6/(ε² K)⌉` (Hutchinson probes), and the
total matvec budget `K + m (t + 1)`.

`stdGaussVecs k n` is the law of `k` independent standard Gaussian vectors in `ℝⁿ`.
-/

namespace DerezinskiEpperlyMeyer2602

open MeasureTheory ProbabilityTheory

noncomputable section

/-- `δ = 1/(16 t²)`. -/
def discDelta (t : ℕ) : ℝ := 1 / (16 * (t : ℝ) ^ 2)

/-- The Chebyshev extremum `λ_{i+1} = (1 + δ - (1 - δ) cos(i π / t)) / 2` on `[δ, 1]`
(`i = 0, …, t`). -/
def discNode (t : ℕ) (i : ℕ) : ℝ :=
  (1 + discDelta t - (1 - discDelta t) * Real.cos ((i : ℝ) * Real.pi / t)) / 2

/-- The `(t + 2)`-point spectral set `S_t^disc = {0, λ_1, …, λ_{t+1}}`. -/
def discSet (t : ℕ) : Set ℝ := insert 0 (Set.range fun i : Fin (t + 1) => discNode t i)

/-- The step function `f_t(x) = 1_{x ≥ δ}`. -/
def discFun (t : ℕ) (x : ℝ) : ℝ := if discDelta t ≤ x then 1 else 0

/-- The interpolating polynomial `p_{t+1}(x) = 1 - ∏_{i=1}^{t+1} (1 - x / λ_i)`. -/
def discPoly (t : ℕ) : Polynomial ℝ :=
  1 - ∏ i : Fin (t + 1), (1 - Polynomial.C (discNode t i)⁻¹ * Polynomial.X)

/-- Gaussian sketch size `K = ⌈√(6(t+1)) / ε⌉`. -/
def sketchSize (t : ℕ) (ε : ℝ) : ℕ := ⌈Real.sqrt (6 * ((t : ℝ) + 1)) / ε⌉₊

/-- Number of Hutchinson probes `m = ⌈6 / (ε² K)⌉`. -/
def probeCount (t : ℕ) (ε : ℝ) : ℕ := ⌈6 / (ε ^ 2 * (sketchSize t ε : ℝ))⌉₊

/-- Total matvec budget `K + m (t + 1)` of the two-stage algorithm. -/
def queryBudget (t : ℕ) (ε : ℝ) : ℕ := sketchSize t ε + probeCount t ε * (t + 1)

/-- The law of `k` independent standard Gaussian vectors in `ℝⁿ` (`k × n` i.i.d. `N(0,1)`
entries; the outer index is the vector, the inner index the coordinate). -/
abbrev stdGaussVecs (k n : ℕ) : Measure (Fin k → Fin n → ℝ) :=
  Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin n => gaussianReal 0 1

end

end DerezinskiEpperlyMeyer2602
