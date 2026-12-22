module

public import ChebBound

@[expose] public section

/-! # Inapprox: exact `(t, 15/32)`-inapproximability on `S_t^disc` (Part I, §1)

* `discNode_*`, `discSet_*`, `discFun_*`: elementary facts about the Chebyshev extrema
  `λ_1 = δ < ⋯ < λ_{t+1} = 1`, the set `S_t^disc`, and the step `f_t` (bounded, nonnegative,
  `sup f_t = 1`, and `f_t(x) = 1_{x ≠ 0}` on `S_t^disc`).
* uses `lemma1_1` (module `ChebBound`): `1 < T_t(z_0) ≤ 17/15`.
* `theorem1`: every real polynomial `p` of degree `≤ t` has
  `max_{S_t^disc} |p - f_t| ≥ E_t = 1/(1 + T_t(z_0)) ≥ 15/32` (Theorem 1), i.e. `f_t` is
  `(t, 15/32)`-inapproximable on `S_t^disc` relative to `M = 1`.
-/

namespace DerezinskiEpperlyMeyer2602

open Polynomial

noncomputable section

/-- `δ = 1/(16 t²)` lies in `(0, 1/16]`. -/
theorem discDelta_pos (t : ℕ) (ht : 1 ≤ t) : 0 < discDelta t := by
  unfold discDelta
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  positivity

theorem discDelta_le (t : ℕ) (ht : 1 ≤ t) : discDelta t ≤ 1 / 16 := by
  unfold discDelta
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsq : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
  have hden : (16 : ℝ) ≤ 16 * (t : ℝ) ^ 2 := by linarith
  exact one_div_le_one_div_of_le (by norm_num) hden

/-- Every node satisfies `δ ≤ λ_{i+1} ≤ 1`; in particular `λ_{i+1} > 0`. -/
theorem discNode_mem_Icc (t : ℕ) (ht : 1 ≤ t) (i : ℕ) :
    discDelta t ≤ discNode t i ∧ discNode t i ≤ 1 := by
  unfold discNode
  have hδ : discDelta t ≤ 1 / 16 := discDelta_le t ht
  have h1 : -1 ≤ Real.cos ((i : ℝ) * Real.pi / t) := Real.neg_one_le_cos _
  have h2 : Real.cos ((i : ℝ) * Real.pi / t) ≤ 1 := Real.cos_le_one _
  constructor <;> nlinarith

/-- The nodes are strictly increasing on `0, …, t`. -/
theorem discNode_strictMonoOn (t : ℕ) (ht : 1 ≤ t) :
    StrictMonoOn (discNode t) (Set.Iic t) := by
  intro i hi j hj hij
  unfold discNode
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj_le : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast hj
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have ha_mem : (i : ℝ) * Real.pi / t ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ ht_pos]
      nlinarith
  have hb_mem : (j : ℝ) * Real.pi / t ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ ht_pos]
      nlinarith
  have hab : (i : ℝ) * Real.pi / t < (j : ℝ) * Real.pi / t := by
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij' hpi) ht_pos
  have hcos : Real.cos ((j : ℝ) * Real.pi / t) < Real.cos ((i : ℝ) * Real.pi / t) :=
    Real.strictAntiOn_cos ha_mem hb_mem hab
  have hδ : discDelta t ≤ 1 / 16 := discDelta_le t ht
  nlinarith

/-- `S_t^disc` is bounded (it lies in `[0, 1]`). -/
theorem discSet_bounded (t : ℕ) (ht : 1 ≤ t) : Bornology.IsBounded (discSet t) := by
  refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
  intro x hx
  rcases hx with rfl | ⟨i, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have ⟨hlo, hhi⟩ := discNode_mem_Icc t ht i
    have hδ : 0 < discDelta t := discDelta_pos t ht
    exact ⟨le_of_lt (lt_of_lt_of_le hδ hlo), hhi⟩

/-- `f_t ≥ 0` on `S_t^disc`. -/
theorem discFun_nonneg (t : ℕ) : ∀ x ∈ discSet t, 0 ≤ discFun t x := by
  intro x _
  unfold discFun
  split_ifs <;> norm_num

/-- On `S_t^disc`, `f_t(x) = 1_{x ≠ 0}`. -/
theorem discFun_eq_of_mem (t : ℕ) (ht : 1 ≤ t) {x : ℝ} (hx : x ∈ discSet t) :
    discFun t x = if x = 0 then 0 else 1 := by
  unfold discFun
  have hδ : 0 < discDelta t := discDelta_pos t ht
  rcases hx with rfl | ⟨i, rfl⟩
  · simp [not_le.mpr hδ]
  · have hlo : discDelta t ≤ discNode t i := (discNode_mem_Icc t ht i).1
    have hne : discNode t i ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ hlo)
    simp [hlo, hne]

/-- `sup_{S_t^disc} f_t = 1` (attained at `λ_{t+1} = 1`). -/
theorem isLUB_discFun (t : ℕ) (ht : 1 ≤ t) : IsLUB (discFun t '' discSet t) 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hnode_t : discNode t t = 1 := by
    unfold discNode
    have harg : (t : ℝ) * Real.pi / (t : ℝ) = Real.pi := by field_simp [ne_of_gt ht_pos]
    rw [harg, Real.cos_pi]
    ring
  have hmem : (1 : ℝ) ∈ discFun t '' discSet t := by
    refine ⟨discNode t t, Or.inr ⟨Fin.last t, rfl⟩, ?_⟩
    rw [hnode_t]
    unfold discFun
    have hδ : discDelta t ≤ 1 := by linarith [discDelta_le t ht]
    simp [hδ]
  have hub : ∀ y ∈ discFun t '' discSet t, y ≤ 1 := by
    rintro y ⟨x, _, rfl⟩
    unfold discFun
    split_ifs <;> norm_num
  exact ⟨hub, fun _ hu => hu hmem⟩

/-- De la Vallée Poussin alternation contradiction: a real polynomial of degree `≤ m`
cannot alternate in sign on `m + 2` strictly increasing points. -/
private lemma false_of_alt_signs {m : ℕ} (h : Polynomial ℝ) (hh : h.natDegree ≤ m)
    (x : Fin (m + 2) → ℝ) (hx : StrictMono x) {ε : ℝ} (hε : 0 < ε)
    (halt : ∀ k : Fin (m + 2), ε ≤ (-1 : ℝ) ^ (k : ℕ) * h.eval (x k)) : False := by
  have hroot : ∀ k : Fin (m + 1),
      ∃ r ∈ Set.Ioo (x k.castSucc) (x k.succ), h.eval r = 0 := by
    intro k
    let s : ℝ := (-1 : ℝ) ^ (k : ℕ)
    have hcont : ContinuousOn (fun u => s * h.eval u) (Set.Icc (x k.castSucc) (x k.succ)) :=
      (continuous_const.mul h.continuous).continuousOn
    have hleft : 0 < s * h.eval (x k.castSucc) :=
      lt_of_lt_of_le hε (halt k.castSucc)
    have hright_neg : s * h.eval (x k.succ) < 0 := by
      have hk1 := halt k.succ
      have hpow : (-1 : ℝ) ^ ((k.succ : Fin (m + 2)) : ℕ) = -s := by
        simp [s, pow_succ]
      rw [hpow] at hk1
      linarith
    have hlt : x k.castSucc < x k.succ := hx k.castSucc_lt_succ
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (s * h.eval (x k.succ)) (s * h.eval (x k.castSucc)) :=
      ⟨hright_neg, hleft⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo' (le_of_lt hlt) hcont h0_mem
    refine ⟨r, hr_mem, ?_⟩
    have hs_ne : s ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hr_eq).resolve_left hs_ne
  choose r hr_mem hr_eval using hroot
  have hr_mono : StrictMono r := by
    intro i j hij
    have h1 : r i < x i.succ := (hr_mem i).2
    have h2 : x i.succ ≤ x j.castSucc := hx.monotone (by
      change (i : ℕ) + 1 ≤ (j : ℕ)
      exact Nat.succ_le_of_lt hij)
    have h3 : x j.castSucc < r j := (hr_mem j).1
    exact lt_trans (lt_of_lt_of_le h1 h2) h3
  have hh_zero : h = 0 := by
    exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero h hr_mono.injective hr_eval
      (by rw [Fintype.card_fin]; omega)
  have h0 := halt 0
  rw [hh_zero, Polynomial.eval_zero, mul_zero] at h0
  linarith

/-- **Theorem 1** (exact `(t, 15/32)`-inapproximability on `S_t^disc`). -/
theorem theorem1 (t : ℕ) (ht : 1 ≤ t) :
    IsInapproximable (discSet t) (discFun t) t (15 / 32) 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hδ_pos : 0 < discDelta t := discDelta_pos t ht
  have hδ_le : discDelta t ≤ 1 / 16 := discDelta_le t ht
  have h1mδ_pos : 0 < 1 - discDelta t := by linarith
  have h1mδ_ne : 1 - discDelta t ≠ 0 := ne_of_gt h1mδ_pos
  have ⟨hT_gt, hT_le⟩ := lemma1_1 t ht
  let δ : ℝ := discDelta t
  let z0 : ℝ := (1 + δ) / (1 - δ)
  let Tval : ℝ := (Chebyshev.T ℝ t).eval z0
  let E : ℝ := 1 / (1 + Tval)
  have hden_pos : 0 < 1 + Tval := by linarith
  have hE_ge : (15 / 32 : ℝ) ≤ E := by
    change (15 / 32 : ℝ) ≤ 1 / (1 + Tval)
    rw [le_div_iff₀ hden_pos]
    linarith
  have hE_pos : 0 < E := by linarith
  let zPoly : Polynomial ℝ := C z0 + C (-2 / (1 - δ)) * X
  let qStar : Polynomial ℝ := C 1 - C E * (Chebyshev.T ℝ t).comp zPoly
  have hz_deg : zPoly.natDegree ≤ 1 := by
    calc zPoly.natDegree
        ≤ max (C z0).natDegree (C (-2 / (1 - δ)) * X).natDegree := natDegree_add_le _ _
      _ ≤ max 0 1 := max_le_max (by simp) (by
          calc (C (-2 / (1 - δ)) * X).natDegree
              ≤ (C (-2 / (1 - δ))).natDegree + X.natDegree := natDegree_mul_le
            _ ≤ 0 + 1 := by simp)
      _ = 1 := by norm_num
  have hT_deg : (Chebyshev.T ℝ t).natDegree ≤ t := by
    rw [Chebyshev.natDegree_T]
    simp
  have hq_deg : qStar.natDegree ≤ t := by
    calc qStar.natDegree
        ≤ max (C (1 : ℝ)).natDegree (C E * (Chebyshev.T ℝ t).comp zPoly).natDegree :=
          natDegree_sub_le _ _
      _ ≤ max 0 t := max_le_max (by simp) (by
          calc (C E * (Chebyshev.T ℝ t).comp zPoly).natDegree
              ≤ (C E).natDegree + ((Chebyshev.T ℝ t).comp zPoly).natDegree := natDegree_mul_le
            _ ≤ 0 + (Chebyshev.T ℝ t).natDegree * zPoly.natDegree := by
                gcongr
                · simp
                · exact natDegree_comp_le
            _ ≤ t * 1 := by
                rw [zero_add]
                exact Nat.mul_le_mul hT_deg hz_deg
            _ = t := mul_one t)
      _ = t := by omega
  let pts : Fin (t + 2) → ℝ := fun k =>
    if k.val = 0 then 0 else discNode t (k.val - 1)
  have hpts_mono : StrictMono pts := by
    intro i j hij
    have hi : i.val < j.val := hij
    by_cases hiz : i.val = 0
    · have hjz : j.val ≠ 0 := by omega
      simp only [pts, hiz, hjz, ↓reduceIte]
      have ⟨hlo, _⟩ := discNode_mem_Icc t ht (j.val - 1)
      exact lt_of_lt_of_le hδ_pos hlo
    · have hjz : j.val ≠ 0 := by omega
      simp only [pts, hiz, hjz, ↓reduceIte]
      apply discNode_strictMonoOn t ht
      · change i.val - 1 ≤ t; omega
      · change j.val - 1 ≤ t; omega
      · omega
  have hpts_mem : ∀ k : Fin (t + 2), pts k ∈ discSet t := by
    intro k
    by_cases hkz : k.val = 0
    · simp only [pts, hkz, ↓reduceIte]
      exact Or.inl rfl
    · simp only [pts, hkz, ↓reduceIte]
      exact Or.inr ⟨⟨k.val - 1, by omega⟩, rfl⟩
  have hq_err : ∀ k : Fin (t + 2),
      qStar.eval (pts k) - discFun t (pts k) = (-1 : ℝ) ^ k.val * E := by
    intro k
    by_cases hkz : k.val = 0
    · simp only [pts, hkz, ↓reduceIte]
      have hf0 : discFun t 0 = 0 := by
        unfold discFun
        simp [not_le.mpr hδ_pos]
      have hz0 : zPoly.eval 0 = z0 := by simp [zPoly]
      have hq0 : qStar.eval 0 = 1 - E * Tval := by
        simp [qStar, eval_comp, hz0, Tval]
      rw [hf0, hq0, pow_zero, one_mul, sub_zero]
      change 1 - 1 / (1 + Tval) * Tval = 1 / (1 + Tval)
      field_simp [ne_of_gt hden_pos]
      ring
    · simp only [pts, hkz, ↓reduceIte]
      set i : ℕ := k.val - 1 with hi_def
      have hk_eq : k.val = i + 1 := by omega
      have hfi : discFun t (discNode t i) = 1 := by
        unfold discFun
        simp [(discNode_mem_Icc t ht i).1]
      have hzi : zPoly.eval (discNode t i) = Real.cos ((i : ℝ) * Real.pi / t) := by
        simp only [zPoly, eval_add, eval_C, eval_mul, eval_X, z0, discNode, δ]
        field_simp [h1mδ_ne]
        ring
      have hTi : (Chebyshev.T ℝ t).eval (Real.cos ((i : ℝ) * Real.pi / t)) = (-1 : ℝ) ^ i := by
        rw [Chebyshev.T_real_cos]
        have harg : (t : ℝ) * ((i : ℝ) * Real.pi / (t : ℝ)) = (i : ℝ) * Real.pi := by
          field_simp [ne_of_gt ht_pos]
        rw [Int.cast_natCast, harg, Real.cos_nat_mul_pi]
      have hqi : qStar.eval (discNode t i) = 1 - E * (-1 : ℝ) ^ i := by
        simp [qStar, eval_comp, hzi, hTi]
      rw [hfi, hqi, hk_eq, pow_succ]
      ring
  intro p hp β hβ
  by_contra hcontra
  push Not at hcontra
  let h : Polynomial ℝ := qStar - p
  have hh_deg : h.natDegree ≤ t :=
    le_trans (natDegree_sub_le _ _) (max_le hq_deg hp)
  have hEβ_pos : 0 < E - β := by linarith
  refine false_of_alt_signs h hh_deg pts hpts_mono hEβ_pos ?_
  intro k
  have hbound : |p.eval (pts k) - discFun t (pts k)| ≤ β := hcontra (pts k) (hpts_mem k)
  have hsign_sq : (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val = 1 := by
    rw [← mul_pow]; norm_num
  have hsign_abs : |(-1 : ℝ) ^ k.val| = 1 := by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have heval : (-1 : ℝ) ^ k.val * h.eval (pts k) =
      E - (-1 : ℝ) ^ k.val * (p.eval (pts k) - discFun t (pts k)) := by
    have hsplit : h.eval (pts k) =
        (qStar.eval (pts k) - discFun t (pts k)) - (p.eval (pts k) - discFun t (pts k)) := by
      simp [h]
    rw [hsplit, hq_err k, mul_sub, ← mul_assoc, hsign_sq, one_mul]
  rw [heval]
  have habs : (-1 : ℝ) ^ k.val * (p.eval (pts k) - discFun t (pts k)) ≤ β := by
    calc (-1 : ℝ) ^ k.val * (p.eval (pts k) - discFun t (pts k))
        ≤ |(-1 : ℝ) ^ k.val * (p.eval (pts k) - discFun t (pts k))| := le_abs_self _
      _ = |(-1 : ℝ) ^ k.val| * |p.eval (pts k) - discFun t (pts k)| := abs_mul _ _
      _ = |p.eval (pts k) - discFun t (pts k)| := by rw [hsign_abs, one_mul]
      _ ≤ β := hbound
  linarith

end

end DerezinskiEpperlyMeyer2602
