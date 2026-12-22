module

public import Setup

@[expose] public section

/-! # Cost: the matvec budget `K + m(t+1) = O(√t/ε + t)` (Part I, Theorem 2)

* `sketchSize_pos`, `probeCount_pos`, `probeCount_ge`: `K ≥ 1`, `m ≥ 1`, `m ≥ 6/(ε² K)`;
* `sketchSize_ge`: `K ≥ √(6(t+1))/ε`;
* `queryBudget_lt`: `K + m(t+1) < 2√(6(t+1))/ε + t + 2`;
* `exists_params_budget_lt`: for every `c > 0` there are `t ≥ 1` and `ε ∈ (0, 1/2)` with
  `K + m(t+1) < c t/ε` (from `K + m(t+1) < (4√3/√t + 3ε) t/ε`).
-/

namespace DerezinskiEpperlyMeyer2602

theorem sketchSize_pos (t : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < sketchSize t ε := by
  unfold sketchSize
  exact Nat.ceil_pos.mpr (by positivity)

theorem sketchSize_ge (t : ℕ) (ε : ℝ) : Real.sqrt (6 * ((t : ℝ) + 1)) / ε ≤ sketchSize t ε := by
  unfold sketchSize
  exact Nat.le_ceil _

theorem probeCount_pos (t : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < probeCount t ε := by
  have hK : (0 : ℝ) < sketchSize t ε := Nat.cast_pos.mpr (sketchSize_pos t hε)
  unfold probeCount
  exact Nat.ceil_pos.mpr (by positivity)

theorem probeCount_ge (t : ℕ) (ε : ℝ) :
    6 / (ε ^ 2 * (sketchSize t ε : ℝ)) ≤ probeCount t ε := by
  unfold probeCount
  exact Nat.le_ceil _

/-- `K + m(t+1) < 2√(6(t+1))/ε + t + 2`. -/
theorem queryBudget_lt (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (queryBudget t ε : ℝ) < 2 * Real.sqrt (6 * ((t : ℝ) + 1)) / ε + t + 2 := by
  set s := Real.sqrt (6 * ((t : ℝ) + 1)) with hs_def
  set K : ℝ := (sketchSize t ε : ℝ)
  set m : ℝ := (probeCount t ε : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr (sketchSize_pos t hε)
  have hK_ge : s / ε ≤ K := sketchSize_ge t ε
  have hs_le : s ≤ ε * K := by
    have := (div_le_iff₀ hε).mp hK_ge
    linarith
  have hs_sq : s ^ 2 = 6 * ((t : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hK_lt : K < s / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_lt : m < 6 / (ε ^ 2 * K) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_term : 6 / (ε ^ 2 * K) * ((t : ℝ) + 1) ≤ s / ε := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hε]
    calc
      6 * ((t : ℝ) + 1) * ε = s ^ 2 * ε := by rw [hs_sq]
      _ = s * ε * s := by ring
      _ ≤ s * ε * (ε * K) := by
        exact mul_le_mul_of_nonneg_left hs_le (by positivity)
      _ = s * (ε ^ 2 * K) := by ring
  have hbud : (queryBudget t ε : ℝ) = K + m * ((t : ℝ) + 1) := by
    unfold queryBudget
    push_cast
    rfl
  rw [hbud]
  have hm_mul_lt : m * ((t : ℝ) + 1) < (6 / (ε ^ 2 * K) + 1) * ((t : ℝ) + 1) :=
    mul_lt_mul_of_pos_right hm_lt (by positivity)
  have h2s_div : 2 * s / ε = s / ε + s / ε := by ring
  rw [h2s_div]
  linarith [hK_lt, hm_mul_lt, hm_term]

/-- The budget is `o(t/ε)`: for every `c > 0` some `t ≥ 1`, `ε ∈ (0, 1/2)` give
`K + m(t+1) < c t / ε`. -/
theorem exists_params_budget_lt (c : ℝ) (hc : 0 < c) :
    ∃ t : ℕ, 1 ≤ t ∧ ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ (queryBudget t ε : ℝ) < c * t / ε := by
  let ε : ℝ := min (c / 6) (1 / 4)
  let t : ℕ := max 1 (⌈192 / c ^ 2⌉₊ + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_lt : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_le : ε ≤ c / 6 := min_le_left _ _
  refine ⟨t, ht1, ε, hε_pos, hε_lt, ?_⟩
  have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have ht_big : 192 / c ^ 2 < (t : ℝ) := by
    have h1 : 192 / c ^ 2 ≤ (⌈192 / c ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈192 / c ^ 2⌉₊ + 1 ≤ t := le_max_right _ _
    have h2R : (⌈192 / c ^ 2⌉₊ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast h2
    linarith
  have hc2t : 192 < c ^ 2 * (t : ℝ) := by
    have := (div_lt_iff₀ (show (0 : ℝ) < c ^ 2 by positivity)).mp ht_big
    linarith
  set s := Real.sqrt (6 * ((t : ℝ) + 1)) with hs_def
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 6 * ((t : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have h2s_lt : 2 * s < c * (t : ℝ) / 2 := by
    have hmul : 192 * (t : ℝ) < c ^ 2 * (t : ℝ) * (t : ℝ) :=
      mul_lt_mul_of_pos_right hc2t ht_pos
    have hsq : (2 * s) ^ 2 < (c * (t : ℝ) / 2) ^ 2 := by
      nlinarith [hs_sq, ht1R, hmul]
    have hct_pos : 0 < c * (t : ℝ) / 2 := by positivity
    nlinarith [hsq, hs_nonneg, hct_pos, mul_self_nonneg (c * (t : ℝ) / 2 - 2 * s)]
  have hεt_le : ε * ((t : ℝ) + 2) ≤ c * (t : ℝ) / 2 := by
    nlinarith [hε_le, ht1R, hc]
  have hq : (queryBudget t ε : ℝ) < 2 * s / ε + (t : ℝ) + 2 := queryBudget_lt t hε_pos
  have hsum : 2 * s / ε + (t : ℝ) + 2 = (2 * s + ε * ((t : ℝ) + 2)) / ε := by
    field_simp
    ring
  have hnum : 2 * s + ε * ((t : ℝ) + 2) < c * (t : ℝ) := by linarith
  calc
    (queryBudget t ε : ℝ) < 2 * s / ε + (t : ℝ) + 2 := hq
    _ = (2 * s + ε * ((t : ℝ) + 2)) / ε := hsum
    _ < c * (t : ℝ) / ε := div_lt_div_of_pos_right hnum hε_pos

end DerezinskiEpperlyMeyer2602
