module

public import Setup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # ChebBound: closed form and sharp bound for `T_t(z_0)` (Part I, Lemma 1.1)

For `z ≥ 1` and `ρ = z + √(z² - 1)`, `T_d(z) = (ρ^d + ρ^{-d})/2`. With `δ = 1/(16t²)`,
`z_0 = (1+δ)/(1-δ)` one has `ρ_0 = (4t+1)/(4t-1)`, and `t ln ρ_0` is decreasing in `t`, so
`1 < T_t(z_0) = cosh(t ln ρ_0) ≤ T_1(z_0) = 17/15` (Lemma 1.1).
-/

namespace DerezinskiEpperlyMeyer2602

open Polynomial

noncomputable section

/-- Upper bound on `log((1+u)/(1-u))` for `0 ≤ u < 1` via the derivative
`g'(u) = 4u⁴ / (3(1 - u²)²) ≥ 0`. -/
private lemma log_ratio_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  let g : ℝ → ℝ := fun x => 2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2)) - Real.log ((1 + x) / (1 - x))
  have hdiff : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (4 * x ^ 4 / (3 * (1 - x ^ 2) ^ 2)) x := by
    intro x hx
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hlog1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using (hasDerivAt_id x |>.const_add 1).log h1px.ne'
    have hlog2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add (1 : ℝ)
      simpa using hsub.log h1mx.ne'
    have hlog_eq : (fun y : ℝ => Real.log ((1 + y) / (1 - y))) =ᶠ[nhds x]
        fun y : ℝ => Real.log (1 + y) - Real.log (1 - y) := by
      filter_upwards [Iio_mem_nhds hx.2, Ioi_mem_nhds (by linarith [hx.1] : (-1 : ℝ) < x)]
        with y hy1 hy2
      have hy1' : y < 1 := hy1
      have hy2' : -1 < y := hy2
      exact Real.log_div (by linarith) (by linarith)
    have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
      refine (hlog1.sub hlog2).congr_of_eventuallyEq hlog_eq |>.congr_deriv ?_
      field_simp [h1px.ne', h1mx.ne', h1mx2.ne']
      ring
    have hrat : HasDerivAt (fun y : ℝ => 2 * y ^ 3 / (3 * (1 - y ^ 2)))
        ((6 * x ^ 2 - 2 * x ^ 4) / (3 * (1 - x ^ 2) ^ 2)) x := by
      have hnum : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (6 * x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).const_mul (2 : ℝ) using 1
        ring
      have hden : HasDerivAt (fun y : ℝ => 3 * (1 - y ^ 2)) (-6 * x) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
          have hsub := (hasDerivAt_pow 2 x).neg.const_add (1 : ℝ)
          refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [sub_eq_add_neg])).congr_deriv ?_
          ring
        convert h1.const_mul (3 : ℝ) using 1
        ring
      have hden_ne : 3 * (1 - x ^ 2) ≠ 0 := by positivity
      refine (hnum.div hden hden_ne).congr_deriv ?_
      field_simp [h1mx2.ne']
      ring
    have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    refine ((hlin.add hrat).sub hlog).congr_deriv ?_
    field_simp [h1mx2.ne']
    ring
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
      exact (hdiff x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
      rw [(hdiff x hx').deriv]
      positivity
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-- Numerical upper bound `exp(101/200) ≤ 5/3` from the degree-3 Taylor remainder bound. -/
private lemma exp_101_div_200_le : Real.exp (101 / 200 : ℝ) ≤ 5 / 3 := by
  have hx0 : (0 : ℝ) ≤ 101 / 200 := by norm_num
  have hx1 : |(101 / 200 : ℝ)| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx1 (n := 4) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, (101 / 200 : ℝ) ^ m / m.factorial) +
      |(101 / 200 : ℝ)| ^ 4 * ((4 + 1 : ℕ) / (Nat.factorial 4 * 4 : ℕ)) ≤ 5 / 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hle := (abs_le.mp hb).2
  linarith

/-- **Lemma 1.1.** With `z_0 = (1+δ)/(1-δ)`, `1 < T_t(z_0) ≤ 17/15`. -/
theorem lemma1_1 (t : ℕ) (ht : 1 ≤ t) :
    1 < (Chebyshev.T ℝ t).eval ((1 + discDelta t) / (1 - discDelta t)) ∧
      (Chebyshev.T ℝ t).eval ((1 + discDelta t) / (1 - discDelta t)) ≤ 17 / 15 := by
  set u : ℝ := 1 / (4 * (t : ℝ))
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hu_pos : 0 < u := by positivity
  have hu_lt1 : u < 1 := by
    dsimp [u]
    rw [div_lt_one (by positivity)]
    linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have hdelta_eq : discDelta t = u ^ 2 := by
    dsimp [discDelta, u]
    field_simp
    ring
  set ρ : ℝ := (1 + u) / (1 - u)
  have hρ_gt1 : 1 < ρ := by
    dsimp [ρ]
    rw [one_lt_div h1mu]
    linarith
  have hρ_pos : 0 < ρ := by linarith
  set θ : ℝ := Real.log ρ
  have hθ_pos : 0 < θ := Real.log_pos hρ_gt1
  have hz_eq : (1 + discDelta t) / (1 - discDelta t) = Real.cosh θ := by
    rw [Real.cosh_eq, Real.exp_log hρ_pos, Real.exp_neg, Real.exp_log hρ_pos, hdelta_eq]
    dsimp [ρ]
    have h1mu2 : 1 - u ^ 2 ≠ 0 := by nlinarith
    field_simp [h1mu.ne', h1pu.ne', h1mu2]
    ring
  have hT_eq : (Chebyshev.T ℝ t).eval ((1 + discDelta t) / (1 - discDelta t)) =
      Real.cosh ((t : ℝ) * θ) := by
    rw [hz_eq]
    have := Chebyshev.T_real_cosh θ (t : ℤ)
    simp [Int.cast_natCast] at this ⊢
  rw [hT_eq]
  refine ⟨?_, ?_⟩
  · have he : 1 < Real.exp ((t : ℝ) * θ) := Real.one_lt_exp_iff.mpr (mul_pos ht_pos hθ_pos)
    have hpos : 0 < Real.exp ((t : ℝ) * θ) := by linarith
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp [hpos.ne']
    nlinarith
  have hpow_le : ρ ^ t ≤ 5 / 3 := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · dsimp [ρ, u]; norm_num
    · have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      have htθ_le : (t : ℝ) * θ ≤ 101 / 200 := by
        have hlog := log_ratio_le u hu_pos.le hu_lt1
        have hmul : (t : ℝ) * θ ≤ (t : ℝ) * (2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2))) :=
          mul_le_mul_of_nonneg_left hlog ht_pos.le
        have hsimp : (t : ℝ) * (2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2))) =
            1 / 2 + 1 / (96 * (t : ℝ) ^ 2 - 6) := by
          dsimp [u]
          have h1 : 16 * (t : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
          have h2 : 96 * (t : ℝ) ^ 2 - 6 = 6 * (16 * (t : ℝ) ^ 2 - 1) := by ring
          have h3 : 1 - (1 / (4 * (t : ℝ))) ^ 2 ≠ 0 := by
            have : (1 / (4 * (t : ℝ))) ^ 2 < 1 := by
              rw [show (1 / (4 * (t : ℝ))) ^ 2 = 1 / (16 * (t : ℝ) ^ 2) by ring]
              rw [div_lt_one (by positivity)]; nlinarith
            linarith
          rw [h2]
          field_simp [ht_pos.ne', h1, h3]
          ring
        have hfrac : 1 / (96 * (t : ℝ) ^ 2 - 6) ≤ 1 / 200 := by
          refine one_div_le_one_div_of_le (by norm_num) ?_
          nlinarith
        linarith
      have hexp_eq : ρ ^ t = Real.exp ((t : ℝ) * θ) := by
        rw [Real.exp_nat_mul, Real.exp_log hρ_pos]
      rw [hexp_eq]
      exact (Real.exp_le_exp.mpr htθ_le).trans exp_101_div_200_le
  have hpow_ge1 : 1 ≤ ρ ^ t := one_le_pow₀ hρ_gt1.le
  rw [Real.cosh_eq, Real.exp_nat_mul, Real.exp_log hρ_pos, Real.exp_neg, Real.exp_nat_mul,
    Real.exp_log hρ_pos]
  have hx_pos : 0 < ρ ^ t := by linarith
  have hquad : 0 ≤ (5 / 3 - ρ ^ t) * (ρ ^ t - 3 / 5) := by nlinarith
  field_simp [hx_pos.ne']
  nlinarith

end

end DerezinskiEpperlyMeyer2602
