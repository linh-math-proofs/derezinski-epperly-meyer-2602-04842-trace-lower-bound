module

public import GaussRank
public import Hutchinson
public import RankMeas
public import SpectralProj
public import Cost

@[expose] public section

/-! # Algorithm: the two-stage `O(√t/ε + t)` adaptive algorithm on `S_t^disc` (Part I, Theorem 2)

Fix `t ≥ 1`, `ε ∈ (0, 1/2)`, `n`, and put `K = ⌈√(6(t+1))/ε⌉`, `m = ⌈6/(ε² K)⌉`. The random
seed is `ω = (g, z)` with `g = (g_1, …, g_K)` and `z = (z_1, …, z_m)` independent families of
i.i.d. standard Gaussian vectors in `ℝⁿ` (`discMeasure`).

* **Stage 1** (`K` matvecs): query `g_1, …, g_K`, read `Y = A G` and `r̂₁ = rank Y`.
  If `r̂₁ < K`, output `r̂₁`.
* **Stage 2** (`m (t+1)` matvecs): for each probe `z_j` query the Krylov chain
  `z_j, A z_j, …, A^t z_j`, so the responses are `A z_j, …, A^{t+1} z_j`, and output the
  Hutchinson estimate `(1/m) ∑_j z_jᵀ p_{t+1}(A) z_j`, where
  `p_{t+1}(A) z_j = ∑_{i=1}^{t+1} c_i A^i z_j` (`c_i` the coefficients of `p_{t+1}`, `c_0 = 0`).

The Stage-2 queries are always issued (the formal model uses exactly `K + m(t+1)` matvecs);
when `r̂₁ < K` their responses are ignored.

Correctness (Theorem 2, proved in `Theorem2`): let `r = rank A = tr f_t(A)`. If `r < K`, Lemma 2.1 gives
`r̂₁ = r` almost surely (exact output). If `r ≥ K`, Lemma 2.1 gives `r̂₁ = K` a.s. and Stage 2
runs on the rank-`r` projection `P = p_{t+1}(A) = f_t(A)`; Chebyshev's inequality with variance
`2r/m` gives failure probability `≤ 2/(m ε² r) ≤ 2/(m ε² K) ≤ 1/3`.
-/

namespace DerezinskiEpperlyMeyer2602

open MeasureTheory ProbabilityTheory Matrix Polynomial

noncomputable section

/-- The seed space `ℝ^{K×n} × ℝ^{m×n}` (sketch vectors, Hutchinson probes). -/
abbrev DiscSeed (t : ℕ) (ε : ℝ) (n : ℕ) : Type :=
  (Fin (sketchSize t ε) → Fin n → ℝ) × (Fin (probeCount t ε) → Fin n → ℝ)

/-- The seed law: independent standard Gaussian sketch vectors and probes. -/
abbrev discMeasure (t : ℕ) (ε : ℝ) (n : ℕ) : Measure (DiscSeed t ε n) :=
  (stdGaussVecs (sketchSize t ε) n).prod (stdGaussVecs (probeCount t ε) n)

/-- The two-stage algorithm with seed `ω = (g, z)`. -/
def discAlg (t : ℕ) (ε : ℝ) (n : ℕ) (ω : DiscSeed t ε n) : MatVecAlgorithm n where
  query h :=
    if hk : h.length < sketchSize t ε then ω.1 ⟨h.length, hk⟩
    else
      if (h.length - sketchSize t ε) % (t + 1) = 0 then
        (if hj : (h.length - sketchSize t ε) / (t + 1) < probeCount t ε then
          ω.2 ⟨(h.length - sketchSize t ε) / (t + 1), hj⟩ else 0)
      else h.getLastD 0
  output h :=
    if (Matrix.of fun (a : Fin n) (k : Fin (sketchSize t ε)) => (h.getD k 0) a).rank <
        sketchSize t ε then
      ((Matrix.of fun (a : Fin n) (k : Fin (sketchSize t ε)) => (h.getD k 0) a).rank : ℝ)
    else
      (∑ j : Fin (probeCount t ε), ∑ i ∈ Finset.range (t + 1),
        (discPoly t).coeff (i + 1) *
          (ω.2 j ⬝ᵥ h.getD (sketchSize t ε + (j : ℕ) * (t + 1) + i) 0)) / probeCount t ε

/-- Closed form of the `idx`-th response: `A g_{idx}` in Stage 1, and `A^{i+1} z_j` at position
`K + j(t+1) + i` (`i ≤ t`) in Stage 2. -/
def discResp (t : ℕ) (ε : ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ω : DiscSeed t ε n)
    (idx : ℕ) : Fin n → ℝ :=
  if hk : idx < sketchSize t ε then A *ᵥ ω.1 ⟨idx, hk⟩
  else
    (A ^ ((idx - sketchSize t ε) % (t + 1) + 1)) *ᵥ
      (if hj : (idx - sketchSize t ε) / (t + 1) < probeCount t ε then
        ω.2 ⟨(idx - sketchSize t ε) / (t + 1), hj⟩ else 0)

theorem responses_length (t : ℕ) (ε : ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ω : DiscSeed t ε n) (k : ℕ) : (responses (discAlg t ε n ω) A k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [responses, List.length_append, ih]

private lemma getLastD_eq_getD_pred {α : Type*} (l : List α) (d : α) (hl : 0 < l.length) :
    l.getLastD d = l.getD (l.length - 1) d := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos hl
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

theorem responses_getD (t : ℕ) (ε : ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ω : DiscSeed t ε n) (k idx : ℕ) (hidx : idx < k) :
    (responses (discAlg t ε n ω) A k).getD idx 0 = discResp t ε A ω idx := by
  induction k generalizing idx with
  | zero => omega
  | succ k ih =>
    simp only [responses]
    have hlen : (responses (discAlg t ε n ω) A k).length = k :=
      responses_length t ε A ω k
    by_cases hlt : idx < k
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact ih idx hlt
    · have heq : idx = k := by omega
      rw [heq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      set h := responses (discAlg t ε n ω) A k
      change A *ᵥ (if hk : h.length < sketchSize t ε then ω.1 ⟨h.length, hk⟩
        else
          if (h.length - sketchSize t ε) % (t + 1) = 0 then
            (if hj : (h.length - sketchSize t ε) / (t + 1) < probeCount t ε then
              ω.2 ⟨(h.length - sketchSize t ε) / (t + 1), hj⟩ else 0)
          else h.getLastD 0) = discResp t ε A ω k
      unfold discResp
      simp only [hlen]
      by_cases hk : k < sketchSize t ε
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        by_cases hmod : (k - sketchSize t ε) % (t + 1) = 0
        · simp [hmod]
        · simp only [hmod, ↓reduceIte]
          set k' := k - sketchSize t ε with hk'_def
          have hk'_pos : 0 < k' := Nat.pos_of_ne_zero fun h0 => hmod (by simp [h0])
          have hk_pos : 0 < k := by omega
          rw [getLastD_eq_getD_pred h 0 (by omega), hlen]
          rw [show h.getD (k - 1) 0 = discResp t ε A ω (k - 1) from ih (k - 1) (by omega)]
          unfold discResp
          have hprev_ge : ¬ k - 1 < sketchSize t ε := by omega
          simp only [hprev_ge, ↓reduceDIte]
          have hsub : k - 1 - sketchSize t ε = k' - 1 := by omega
          rw [hsub]
          set q := k' / (t + 1)
          set r := k' % (t + 1)
          have hr_pos : 0 < r := Nat.pos_of_ne_zero hmod
          have hr_lt : r < t + 1 := Nat.mod_lt k' (Nat.succ_pos t)
          have hdivmod : (t + 1) * q + r = k' := Nat.div_add_mod k' (t + 1)
          have hk'1 : k' - 1 = (r - 1) + (t + 1) * q := by omega
          have hq_eq : (k' - 1) / (t + 1) = q := by
            rw [hk'1, Nat.add_mul_div_left _ _ (Nat.succ_pos t),
              Nat.div_eq_of_lt (by omega), zero_add]
          have hr_eq : (k' - 1) % (t + 1) = r - 1 := by
            rw [hk'1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hq_eq, hr_eq, Nat.sub_add_cancel hr_pos, Matrix.mulVec_mulVec, ← pow_succ']

/-- Closed form of the output after `K + m(t+1)` matvecs. -/
theorem run_eq (t : ℕ) (ε : ℝ) (hε : 0 < ε) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ω : DiscSeed t ε n) :
    run (discAlg t ε n ω) A (queryBudget t ε) =
      if (A * Matrix.of (fun a k => ω.1 k a)).rank < sketchSize t ε then
        ((A * Matrix.of (fun a k => ω.1 k a)).rank : ℝ)
      else hutchEstimate (aeval A (discPoly t)) ω.2 := by
  have _ := hε
  unfold run
  set h := responses (discAlg t ε n ω) A (queryBudget t ε)
  change (if (Matrix.of fun (a : Fin n) (k : Fin (sketchSize t ε)) => (h.getD k 0) a).rank <
        sketchSize t ε then
      ((Matrix.of fun (a : Fin n) (k : Fin (sketchSize t ε)) => (h.getD k 0) a).rank : ℝ)
    else
      (∑ j : Fin (probeCount t ε), ∑ i ∈ Finset.range (t + 1),
        (discPoly t).coeff (i + 1) *
          (ω.2 j ⬝ᵥ h.getD (sketchSize t ε + (j : ℕ) * (t + 1) + i) 0)) / probeCount t ε) =
    if (A * Matrix.of (fun a k => ω.1 k a)).rank < sketchSize t ε then
      ((A * Matrix.of (fun a k => ω.1 k a)).rank : ℝ)
    else hutchEstimate (aeval A (discPoly t)) ω.2
  have hY :
      Matrix.of (fun (a : Fin n) (k : Fin (sketchSize t ε)) => (h.getD k 0) a) =
        A * Matrix.of (fun a k => ω.1 k a) := by
    ext a k
    have hk_lt : (k : ℕ) < queryBudget t ε := by
      unfold queryBudget
      omega
    simp only [Matrix.of_apply]
    rw [show h.getD k 0 = discResp t ε A ω k from
      responses_getD t ε A ω (queryBudget t ε) k hk_lt]
    unfold discResp
    simp only [k.isLt, ↓reduceDIte, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.eta]
  rw [hY]
  split_ifs with hr
  · rfl
  · unfold hutchEstimate
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpoly : aeval A (discPoly t) =
        ∑ i ∈ Finset.range (t + 1), (discPoly t).coeff (i + 1) • (A ^ (i + 1)) := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (discPoly_natDegree_le t)),
        Finset.sum_range_succ', discPoly_coeff_zero, zero_smul, add_zero]
    rw [hpoly, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < t + 1 := Finset.mem_range.mp hi
    have hidx_lt : sketchSize t ε + (j : ℕ) * (t + 1) + i < queryBudget t ε := by
      unfold queryBudget
      have hj : (j : ℕ) + 1 ≤ probeCount t ε := j.isLt
      have hmul : ((j : ℕ) + 1) * (t + 1) ≤ probeCount t ε * (t + 1) :=
        Nat.mul_le_mul_right (t + 1) hj
      rw [Nat.add_mul, one_mul] at hmul
      omega
    rw [responses_getD t ε A ω (queryBudget t ε) _ hidx_lt]
    unfold discResp
    have hge : ¬ sketchSize t ε + (j : ℕ) * (t + 1) + i < sketchSize t ε := by omega
    simp only [hge, ↓reduceDIte]
    have hsub : sketchSize t ε + (j : ℕ) * (t + 1) + i - sketchSize t ε =
        i + (t + 1) * (j : ℕ) := by
      ring_nf; omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi_lt,
      Nat.add_mul_div_left _ _ (Nat.succ_pos t), Nat.div_eq_of_lt hi_lt, zero_add]
    simp only [j.isLt, ↓reduceDIte, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

end

end DerezinskiEpperlyMeyer2602
