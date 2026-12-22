module

public import Algorithm

@[expose] public section

/-! # Theorem2: correctness of the two-stage algorithm (Part I, Theorem 2)

Let `A` be real symmetric with spectrum in `S_t^disc` and `r = rank A = tr f_t(A)`.
* `r < K`: by Lemma 2.1, `rank(AG) = r < K` almost surely, so Stage 1 outputs `r` exactly.
* `r ≥ K`: by Lemma 2.1, `rank(AG) = K` almost surely, so the output is the Hutchinson estimate
  for the rank-`r` projection `P = p_{t+1}(A)`; Chebyshev's inequality (variance `2r/m`) bounds
  the failure probability by `2/(m ε² r) ≤ 2/(m ε² K) ≤ 1/3`.
The output is a measurable function of the seed (`measurable_run`).
-/

namespace DerezinskiEpperlyMeyer2602

open MeasureTheory ProbabilityTheory Matrix Polynomial

noncomputable section

theorem measurable_run (t : ℕ) (ε : ℝ) (hε : 0 < ε) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun ω : DiscSeed t ε n => run (discAlg t ε n ω) A (queryBudget t ε)) := by
  have heq : (fun ω : DiscSeed t ε n => run (discAlg t ε n ω) A (queryBudget t ε)) =
      fun ω => if (A * Matrix.of (fun a k => ω.1 k a)).rank < sketchSize t ε then
        ((A * Matrix.of (fun a k => ω.1 k a)).rank : ℝ)
      else hutchEstimate (aeval A (discPoly t)) ω.2 :=
    funext (run_eq t ε hε A)
  rw [heq]
  have hrank_eq : ∀ g : Fin (sketchSize t ε) → Fin n → ℝ,
      (A * Matrix.of (fun a k => g k a)).rank =
        (Matrix.of fun a k => (A *ᵥ g k) a).rank := by
    intro g
    congr 1
  have hmul_cont : Continuous (fun g : Fin (sketchSize t ε) → Fin n → ℝ =>
      fun k => A *ᵥ g k) := by
    refine continuous_pi fun k => continuous_pi fun a => ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hrank_meas : Measurable (fun ω : DiscSeed t ε n =>
      (A * Matrix.of (fun a k => ω.1 k a)).rank) := by
    simp_rw [hrank_eq]
    exact (measurable_rank_cols n (sketchSize t ε)).comp (hmul_cont.measurable.comp measurable_fst)
  refine Measurable.ite (measurableSet_lt hrank_meas measurable_const) ?_ ?_
  · exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hrank_meas
  · exact (continuous_hutchEstimate (aeval A (discPoly t))).measurable.comp measurable_snd

/-- **Theorem 2** (the two-stage algorithm achieves relative error `ε` w.p. `≥ 2/3` on every
symmetric `A ∈ ℝ^{n×n}` with spectrum in `S_t^disc`, for every `n`). -/
theorem theorem2 (t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (n : ℕ) :
    SolvesRelTrace (discMeasure t ε n) (discAlg t ε n) (queryBudget t ε) (discSet t)
      (discFun t) ε := by
  intro A hA hS
  have hrun_meas : Measurable (fun ω : DiscSeed t ε n =>
      run (discAlg t ε n ω) A (queryBudget t ε)) := measurable_run t ε hε0 A
  refine ⟨hrun_meas, ?_⟩
  set K := sketchSize t ε
  set m := probeCount t ε
  set μ₁ := stdGaussVecs K n
  set μ₂ := stdGaussVecs m n
  set μ := discMeasure t ε n
  have hK_pos : 0 < K := sketchSize_pos t hε0
  have hm_pos : 0 < m := probeCount_pos t hε0
  have htr_eq : (A.rank : ℝ) = traceFun (discFun t) A hA := rank_eq_traceFun t ht A hA hS
  have hae1 : ∀ᵐ g ∂μ₁, (A * Matrix.of (fun a k => g k a)).rank = min A.rank K :=
    lemma2_1 n K A
  have hae : ∀ᵐ ω ∂μ, (A * Matrix.of (fun a k => ω.1 k a)).rank = min A.rank K :=
    (measurePreserving_fst (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae hae1
  set S_succ : Set (DiscSeed t ε n) :=
    {ω | |run (discAlg t ε n ω) A (queryBudget t ε) - traceFun (discFun t) A hA| ≤
      ε * traceFun (discFun t) A hA}
  have hS_meas : MeasurableSet S_succ :=
    measurableSet_le (continuous_abs.measurable.comp (hrun_meas.sub measurable_const))
      measurable_const
  by_cases hr : A.rank < K
  · have hsucc_ae : ∀ᵐ ω ∂μ, ω ∈ S_succ := by
      filter_upwards [hae] with ω hω
      change |run (discAlg t ε n ω) A (queryBudget t ε) - traceFun (discFun t) A hA| ≤
        ε * traceFun (discFun t) A hA
      rw [run_eq t ε hε0 A ω, hω, min_eq_left (le_of_lt hr), ite_eq_left hr, ← htr_eq, sub_self,
        abs_zero]
      positivity
    have hcompl_zero : μ S_succᶜ = 0 := by rwa [ae_iff] at hsucc_ae
    have hmeas_eq_one : μ S_succ = 1 := (prob_compl_eq_zero_iff hS_meas).mp hcompl_zero
    rw [hmeas_eq_one]
    have h1 : (2 / 3 : ENNReal) ≤ 3 / 3 := by gcongr; norm_num
    rwa [ENNReal.div_self (by norm_num) (by norm_num)] at h1
  · push Not at hr
    set P := aeval A (discPoly t)
    have hP_herm : P.IsHermitian := discProj_isHermitian t A hA
    have hP_idem : P * P = P := discProj_mul_self t ht A hA hS
    have hP_tr : P.trace = (A.rank : ℝ) := by rw [discProj_trace t ht A hA hS, htr_eq]
    let N : Set (DiscSeed t ε n) := {ω | (A * Matrix.of (fun a k => ω.1 k a)).rank ≠ min A.rank K}
    let E : Set (Fin m → Fin n → ℝ) := {z | ε * (A.rank : ℝ) ≤ |hutchEstimate P z - P.trace|}
    have hN_zero : μ N = 0 := by rwa [ae_iff] at hae
    have hsub : S_succᶜ ⊆ N ∪ Prod.snd ⁻¹' E := by
      intro ω hω
      simp only [S_succ, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      by_cases hωN : ω ∈ N
      · exact Or.inl hωN
      · refine Or.inr ?_
        simp only [N, Set.mem_ofPred_eq, not_not] at hωN
        rw [run_eq t ε hε0 A ω, hωN, min_eq_right hr, ite_eq_right (lt_irrefl K)] at hω
        simp only [Set.mem_preimage, E]
        rw [hP_tr, htr_eq]
        exact le_of_lt hω
    have hsnd_meas : μ (Prod.snd ⁻¹' E) = μ₂ E := by
      have : Prod.snd ⁻¹' E = (Set.univ : Set (Fin K → Fin n → ℝ)) ×ˢ E := by
        ext ⟨g, z⟩
        simp
      rw [this, Measure.prod_prod, measure_univ, one_mul]
    have hcompl_le : μ S_succᶜ ≤ 1 / 3 := by
      calc μ S_succᶜ
          ≤ μ (N ∪ Prod.snd ⁻¹' E) := measure_mono hsub
        _ ≤ μ N + μ (Prod.snd ⁻¹' E) := measure_union_le _ _
        _ = 0 + μ₂ E := by rw [hN_zero, hsnd_meas]
        _ = μ₂ E := zero_add _
        _ ≤ ENNReal.ofReal (2 * (P * P).trace / ((m : ℝ) * (ε * (A.rank : ℝ)) ^ 2)) := by
              have hr_pos : (0 : ℝ) < A.rank := by
                have : 0 < A.rank := lt_of_lt_of_le hK_pos hr
                exact_mod_cast this
              exact hutch_tail n m hm_pos P hP_herm (by positivity)
        _ ≤ ENNReal.ofReal (1 / 3) := by
              apply ENNReal.ofReal_le_ofReal
              rw [hP_idem, hP_tr]
              have hK_R_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
              have hr_ge : (K : ℝ) ≤ (A.rank : ℝ) := by exact_mod_cast hr
              have hr_R_pos : (0 : ℝ) < A.rank := lt_of_lt_of_le hK_R_pos hr_ge
              have hm_R_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
              have hm_ge : 6 / (ε ^ 2 * (K : ℝ)) ≤ (m : ℝ) := probeCount_ge t ε
              have h6 : 6 ≤ (m : ℝ) * (ε ^ 2 * (K : ℝ)) :=
                (div_le_iff₀ (by positivity)).mp hm_ge
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have h1 : 6 * (A.rank : ℝ) ≤ (m : ℝ) * (ε ^ 2 * (K : ℝ)) * (A.rank : ℝ) :=
                mul_le_mul_of_nonneg_right h6 (le_of_lt hr_R_pos)
              have h2 : (m : ℝ) * ε ^ 2 * (A.rank : ℝ) * (K : ℝ) ≤
                  (m : ℝ) * ε ^ 2 * (A.rank : ℝ) * (A.rank : ℝ) :=
                mul_le_mul_of_nonneg_left hr_ge (by positivity)
              linarith
        _ = 1 / 3 := by
              rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
                ENNReal.ofReal_ofNat]
    have h1 : (1 : ENNReal) = μ S_succ + μ S_succᶜ := by
      have := prob_compl_eq_one_sub (μ := μ) hS_meas
      rw [this, add_tsub_cancel_of_le prob_le_one]
    have h23 : (2 / 3 : ENNReal) + 1 / 3 = 1 := by
      rw [← ENNReal.add_div, show (2 : ENNReal) + 1 = 3 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]
    have hsum : (2 / 3 : ENNReal) + 1 / 3 ≤ μ S_succ + 1 / 3 := by
      calc (2 / 3 : ENNReal) + 1 / 3 = 1 := h23
        _ = μ S_succ + μ S_succᶜ := h1
        _ ≤ μ S_succ + 1 / 3 := add_le_add_right hcompl_le _
    exact (ENNReal.add_le_add_iff_right (by simp : (1 / 3 : ENNReal) ≠ ⊤)).mp hsum

end

end DerezinskiEpperlyMeyer2602
