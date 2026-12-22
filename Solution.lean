module

public import Basic
public import Inapprox
public import Theorem2

@[expose] public section

/-! # Solution: disproof of the relative-error `Ω(t/ε)` matvec lower bound for `tr(f(A))`

Source: M. Dereziński, E. N. Epperly, R. A. Meyer, *The matrix-vector complexity of `Ax = b`*,
COLT 2026, `arXiv:2602.04842`, §4 (Conclusion), last open question. Answer: **no**.

The counterexample is Part I of the disproof (finite spectrum, no logarithmic factors):
* `Setup` — `δ = 1/(16t²)`, the Chebyshev extrema `λ_1 = δ < ⋯ < λ_{t+1} = 1`, the set
  `S_t^disc = {0, λ_1, …, λ_{t+1}}`, the step `f_t = 1_{x ≥ δ}`, the interpolant `p_{t+1}`, and
  the parameters `K = ⌈√(6(t+1))/ε⌉`, `m = ⌈6/(ε²K)⌉`.
* `ChebBound`, `Inapprox` — Lemma 1.1 and Theorem 1: `f_t` is `(t, 15/32)`-inapproximable on `S_t^disc`.
* `GaussRank` — Lemma 2.1: `rank(AG) = min(rank A, K)` almost surely.
* `Hutchinson`, `SpectralProj`, `RankMeas` — the Chebyshev tail of Gaussian Hutchinson, the
  identity `p_{t+1}(A) = f_t(A)` (a projection of rank `tr f_t(A)`), and measurability.
* `Algorithm`, `Theorem2` — Theorem 2: the two-stage algorithm solves relative-error trace estimation of
  `f_t` on `S_t^disc` with probability `≥ 2/3`, for every `n`, with `K + m(t+1)` matvecs.
* `Cost` — `K + m(t+1) < 2√(6(t+1))/ε + t + 2 = O(√t/ε + t)`, which is `< c t/ε` for suitable
  `t ≥ 1`, `ε ∈ (0, 1/2)` whatever `c > 0` is.

Hence with `α = 15/32`, no constant `c > 0` can satisfy `RelErrorLowerBound`.
-/

namespace DerezinskiEpperlyMeyer2602

open MeasureTheory

/-- Whether the relative-error `Ω(t/ε)` lower bound `RelErrorLowerBound` holds. -/
def answer : Bool := false

/-- Main target (`arXiv:2602.04842`, §4): decide the relative-error `Ω(t/ε)` lower bound for
spectral-sum estimation of `(t, α)`-inapproximable functions. -/
theorem main_target : if answer then RelErrorLowerBound else ¬ RelErrorLowerBound := by
  simp only [answer, Bool.false_eq_true, ite_false]
  intro h
  obtain ⟨c, hc, H⟩ := h (15 / 32) (by norm_num) (by norm_num)
  obtain ⟨t, ht, ε, hε0, hε1, hlt⟩ := exists_params_budget_lt c hc
  obtain ⟨N, hN⟩ := H (discSet t) (discSet_bounded t ht) t ht ε hε0 hε1 (discFun t) 1
    (discFun_nonneg t) (isLUB_discFun t ht) one_pos (theorem1 t ht)
  have hle := hN N le_rfl (DiscSeed t ε N) inferInstance (discMeasure t ε N) inferInstance
    (discAlg t ε N) (queryBudget t ε) (theorem2 t ht ε hε0 hε1 N)
  linarith

end DerezinskiEpperlyMeyer2602
