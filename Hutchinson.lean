module

public import Setup
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! # Hutchinson: Chebyshev tail of the Gaussian Girard–Hutchinson estimator (Part I, Theorem 2)

For a real symmetric `B ∈ ℝ^{n×n}` and `m ≥ 1` i.i.d. standard Gaussian probes `z_1, …, z_m`,
the estimator `(1/m) ∑_j z_jᵀ B z_j` has mean `tr B` and variance `2 tr(B²)/m`, so by
Chebyshev's inequality
`P[|(1/m) ∑_j z_jᵀ B z_j - tr B| ≥ s] ≤ 2 tr(B²) / (m s²)` for every `s > 0`.
(For an orthogonal projection `B` of rank `r` this is the `χ²_r` computation in the proof of
Theorem 2: mean `r`, variance `2r`.)
-/

namespace DerezinskiEpperlyMeyer2602

open MeasureTheory ProbabilityTheory Matrix Filter Topology

noncomputable section

/-- The Girard–Hutchinson estimate `(1/m) ∑_j z_jᵀ B z_j`. -/
def hutchEstimate {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (z : Fin m → Fin n → ℝ) : ℝ :=
  (∑ j, z j ⬝ᵥ (B *ᵥ z j)) / m

/-- The estimate is continuous (hence measurable) in the probes. -/
theorem continuous_hutchEstimate {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun z : Fin m → Fin n → ℝ => hutchEstimate B z) := by
  unfold hutchEstimate
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

/-! ## Moments of the standard real Gaussian `N(0, 1)` -/

private lemma integral_sq_stdGauss : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at hv
  simpa [integral_id_gaussianReal] using hv

private lemma tendsto_poly_mul_gaussian_atTop :
    Tendsto (fun x : ℝ => -(x ^ 3 + 3 * x) * Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 3 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
  have h2 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine squeeze_zero_norm' (a := fun x : ℝ => x ^ 3 * Real.exp (-x) + 3 * (x * Real.exp (-x))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
      abs_of_nonneg (by positivity)]
    have hexp : Real.exp (-(x ^ 2) / 2) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc (x ^ 3 + 3 * x) * Real.exp (-(x ^ 2) / 2)
        ≤ (x ^ 3 + 3 * x) * Real.exp (-x) := by gcongr
      _ = x ^ 3 * Real.exp (-x) + 3 * (x * Real.exp (-x)) := by ring
  · simpa using h1.add (h2.const_mul 3)

private lemma tendsto_poly_mul_gaussian_atBot :
    Tendsto (fun x : ℝ => -(x ^ 3 + 3 * x) * Real.exp (-(x ^ 2) / 2)) atBot (𝓝 0) := by
  have h := (tendsto_poly_mul_gaussian_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr (fun x => ?_) |>.trans (by simp)
  dsimp [Function.comp_def]
  ring_nf

private lemma integral_pow_four_stdGauss : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have hL4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal' 4 (by simp)
  have hi4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    have h := hL4.integrable_norm_pow' (p := 4)
    simpa [Real.norm_eq_abs, Even.pow_abs (⟨2, rfl⟩ : Even 4)] using h
  have hi_sub : Integrable (fun x : ℝ => x ^ 4 - 3) (gaussianReal 0 1) :=
    hi4.sub (integrable_const 3)
  rw [show (3 : ℝ) = ∫ _x : ℝ, (3 : ℝ) ∂gaussianReal 0 1 by simp]
  refine eq_of_sub_eq_zero ?_
  rw [← integral_sub hi4 (integrable_const 3)]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  set c : ℝ := (√(2 * Real.pi))⁻¹
  have hfactor : (fun x : ℝ => c * Real.exp (-x ^ 2 / 2) * (x ^ 4 - 3)) =
      fun x => c * ((x ^ 4 - 3) * Real.exp (-x ^ 2 / 2)) := by ext x; ring
  rw [hfactor, integral_const_mul]
  have hint_lebesgue : Integrable (fun x : ℝ => (x ^ 4 - 3) * Real.exp (-x ^ 2 / 2)) volume := by
    have h1 : Integrable (fun x : ℝ => c * Real.exp (-x ^ 2 / 2) * (x ^ 4 - 3)) volume := by
      have h := hi_sub
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (ae_of_all _ fun _ => by simp [gaussianPDF])] at h
      refine h.congr (ae_of_all _ fun x => ?_)
      simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)), c]
      ring
    have hc : c ≠ 0 := by positivity
    have h2 := h1.const_mul c⁻¹
    refine h2.congr (ae_of_all _ fun x => ?_)
    field_simp [hc]
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun x : ℝ => -(x ^ 3 + 3 * x) * Real.exp (-(x ^ 2) / 2))
        ((x ^ 4 - 3) * Real.exp (-(x ^ 2) / 2)) x := by
    intro x
    have hp : HasDerivAt (fun x : ℝ => -(x ^ 3 + 3 * x)) (-(3 * x ^ 2 + 3)) x := by
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      have h1 : HasDerivAt (fun x : ℝ => 3 * x) 3 x := by simpa using (hasDerivAt_id x).const_mul 3
      exact (h3.add h1).neg
    have he : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2))
        (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
      have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-x) x := by
        have h := (hasDerivAt_pow 2 x).neg.div_const 2
        convert h using 1; ring
      exact hsq.exp
    convert hp.mul he using 1; ring
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hint_lebesgue
    tendsto_poly_mul_gaussian_atBot tendsto_poly_mul_gaussian_atTop
  rw [hzero, sub_self, mul_zero]

/-! ## Single-probe moments and variance for `z ~ N(0, I_n)` -/

private abbrev stdGaussVec (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1

private lemma memLp_coord_stdGaussVec {n : ℕ} (i : Fin n) :
    MemLp (fun z : Fin n → ℝ => z i) 4 (stdGaussVec n) := by
  have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have h : MemLp (id : ℝ → ℝ) 4 ((stdGaussVec n).map (fun z : Fin n → ℝ => z i)) := by
    rw [hmp.map_eq]
    exact memLp_id_gaussianReal' 4 (by simp)
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply i).aemeasurable).mp h

private lemma integral_coord_pow_stdGaussVec {n : ℕ} (i : Fin n) (k : ℕ) :
    ∫ z : Fin n → ℝ, z i ^ k ∂stdGaussVec n = ∫ x : ℝ, x ^ k ∂gaussianReal 0 1 := by
  have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]

private lemma memLp_mul_coord {n : ℕ} (i j : Fin n) :
    MemLp (fun z : Fin n → ℝ => z i * z j) 2 (stdGaussVec n) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  exact (memLp_coord_stdGaussVec i).fun_mul (memLp_coord_stdGaussVec j)

private lemma memLp_quadForm_stdGaussVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    MemLp (fun z : Fin n → ℝ => z ⬝ᵥ (B *ᵥ z)) 2 (stdGaussVec n) := by
  have hrew : (fun z : Fin n → ℝ => z ⬝ᵥ (B *ᵥ z)) =
      fun z => ∑ i : Fin n, ∑ j : Fin n, B i j * (z i * z j) := by
    ext z
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
    (memLp_mul_coord i j).const_mul (B i j)

private lemma integral_coord_mul_stdGaussVec {n : ℕ} (i j : Fin n) :
    ∫ z : Fin n → ℝ, z i * z j ∂stdGaussVec n = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp only [ite_true, ← sq, integral_coord_pow_stdGaussVec, integral_sq_stdGauss]
  · simp only [h, ite_false]
    have hind : iIndepFun (fun k (z : Fin n → ℝ) => z k) (stdGaussVec n) :=
      iIndepFun_pi (fun _ => aemeasurable_id)
    rw [show (fun z : Fin n → ℝ => z i * z j) = (fun z => z i) * (fun z => z j) from rfl,
      (hind.indepFun h).integral_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable]
    have h0 : ∫ z : Fin n → ℝ, z i ∂stdGaussVec n = 0 := by
      simpa using integral_coord_pow_stdGaussVec i 1
    rw [h0, zero_mul]

private lemma integral_quadForm_stdGaussVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∫ z : Fin n → ℝ, z ⬝ᵥ (B *ᵥ z) ∂stdGaussVec n = B.trace := by
  have hrew : (fun z : Fin n → ℝ => z ⬝ᵥ (B *ᵥ z)) =
      fun z => ∑ i : Fin n, ∑ j : Fin n, B i j * (z i * z j) := by
    ext z
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  rw [integral_finsetSum (s := Finset.univ)
    (f := fun (i : Fin n) (z : Fin n → ℝ) => ∑ j : Fin n, B i j * (z i * z j))
    (fun i _ => integrable_finsetSum _ fun j _ =>
      ((memLp_mul_coord i j).integrable one_le_two).const_mul _)]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum (s := Finset.univ)
    (f := fun (j : Fin n) (z : Fin n → ℝ) => B i j * (z i * z j))
    (fun j _ => ((memLp_mul_coord i j).integrable one_le_two).const_mul _)]
  simp only [integral_const_mul, integral_coord_mul_stdGaussVec, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma prod_gauss_moments {n : ℕ} (g : ℕ → ℝ)
    (e0 : g 0 = 1) (e1 : g 1 = 0) (e2 : g 2 = 1) (e4 : g 4 = 3)
    (i j k l : Fin n) :
    ∏ r : Fin n, g ((if r = i then 1 else 0) + (if r = j then 1 else 0) +
        (if r = k then 1 else 0) + (if r = l then 1 else 0)) =
      (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      (if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  by_cases hij : i = j
  · subst j
    by_cases hkl : k = l
    · subst l
      by_cases hik : i = k
      · subst k
        rw [Finset.prod_eq_single i (fun r _ hr => by simp only [hr, ite_false, add_zero, e0])
          (by simp)]
        simp only [ite_true, Nat.reduceAdd, e4]
        norm_num
      · rw [Finset.prod_eq_mul i k hik (fun r _ hr => by simp only [hr.1, hr.2, ite_false, add_zero, e0])
          (by simp) (by simp)]
        simp only [hik, Ne.symm hik, ite_true, ite_false, add_zero, zero_add, Nat.reduceAdd, e2]
        norm_num
    · by_cases hik : i = k
      · subst k
        rw [Finset.prod_eq_zero (Finset.mem_univ l)
          (by simp only [Ne.symm hkl, ite_true, ite_false, add_zero, zero_add, e1])]
        simp only [hkl, ite_true, ite_false]
        norm_num
      · rw [Finset.prod_eq_zero (Finset.mem_univ k)
          (by simp only [hkl, Ne.symm hik, ite_true, ite_false, add_zero, zero_add, e1])]
        simp only [hkl, hik, ite_true, ite_false]
        norm_num
  · by_cases hik : i = k
    · subst k
      by_cases hjl : j = l
      · subst l
        rw [Finset.prod_eq_mul i j hij (fun r _ hr => by simp only [hr.1, hr.2, ite_false, add_zero, e0])
          (by simp) (by simp)]
        simp only [hij, Ne.symm hij, ite_true, ite_false, add_zero, zero_add, Nat.reduceAdd, e2]
        norm_num
      · rw [Finset.prod_eq_zero (Finset.mem_univ j)
          (by simp only [hjl, Ne.symm hij, ite_true, ite_false, add_zero, zero_add, e1])]
        simp only [hij, Ne.symm hij, hjl, ite_true, ite_false]
        norm_num
    · by_cases hil : i = l
      · subst l
        by_cases hjk : j = k
        · subst k
          rw [Finset.prod_eq_mul i j hij (fun r _ hr => by simp only [hr.1, hr.2, ite_false, add_zero, e0])
            (by simp) (by simp)]
          simp only [hij, Ne.symm hij, ite_true, ite_false, add_zero, zero_add, Nat.reduceAdd, e2]
          norm_num
        · rw [Finset.prod_eq_zero (Finset.mem_univ j)
            (by simp only [hjk, Ne.symm hij, ite_true, ite_false, add_zero, zero_add, e1])]
          simp only [hij, hjk, hik, ite_true, ite_false]
          norm_num
      · rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp only [hij, hik, hil, ite_true, ite_false, add_zero, e1])]
        simp only [hij, hik, hil, ite_false]
        norm_num

private lemma integral_quad_monomial_stdGaussVec {n : ℕ} (i j k l : Fin n) :
    ∫ z : Fin n → ℝ, z i * z j * (z k * z l) ∂stdGaussVec n =
      (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      (if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  have hind : iIndepFun (fun r (z : Fin n → ℝ) => z r) (stdGaussVec n) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hpow (z : Fin n → ℝ) :
      z i * z j * (z k * z l) =
        ∏ r : Fin n, z r ^ ((if r = i then 1 else 0) + (if r = j then 1 else 0) +
          (if r = k then 1 else 0) + (if r = l then 1 else 0)) := by
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  simp_rw [hpow]
  have hprod := hind.integral_fun_prod_comp
    (f := fun r (x : ℝ) => x ^ ((if r = i then 1 else 0) + (if r = j then 1 else 0) +
      (if r = k then 1 else 0) + (if r = l then 1 else 0)))
    (fun r => (measurable_pi_apply r).aemeasurable)
    (fun r => (by fun_prop : Continuous fun x : ℝ => _).aestronglyMeasurable)
  refine hprod.trans ?_
  simp_rw [integral_coord_pow_stdGaussVec]
  refine prod_gauss_moments (fun a => ∫ x : ℝ, x ^ a ∂gaussianReal 0 1) ?_ ?_ ?_ ?_ i j k l
  · simp
  · simp [integral_id_gaussianReal]
  · exact integral_sq_stdGauss
  · exact integral_pow_four_stdGauss

private lemma variance_quadForm_stdGaussVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.IsHermitian) :
    Var[fun z : Fin n → ℝ => z ⬝ᵥ (B *ᵥ z); stdGaussVec n] = 2 * (B * B).trace := by
  have hL2 := memLp_quadForm_stdGaussVec B
  have hmean := integral_quadForm_stdGaussVec B
  rw [variance_eq_sub hL2, hmean]
  have hrew (z : Fin n → ℝ) :
      (z ⬝ᵥ (B *ᵥ z)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          B i j * B k l * (z i * z j * (z k * z l)) := by
    have hq : z ⬝ᵥ (B *ᵥ z) = ∑ i : Fin n, ∑ j : Fin n, B i j * (z i * z j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hint_m (i j k l : Fin n) :
      Integrable (fun z : Fin n → ℝ => z i * z j * (z k * z l)) (stdGaussVec n) :=
    (memLp_mul_coord i j).integrable_mul (memLp_mul_coord k l)
  change (∫ z, (z ⬝ᵥ (B *ᵥ z)) ^ 2 ∂stdGaussVec n) - B.trace ^ 2 = 2 * (B * B).trace
  simp_rw [hrew]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (hint_m i j k l).const_mul _]
  have hsum :
      (∑ i : Fin n, ∫ z : Fin n → ℝ, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          B i j * B k l * (z i * z j * (z k * z l)) ∂stdGaussVec n) =
      B.trace ^ 2 + ∑ i : Fin n, ∑ j : Fin n, B i j * B i j +
        ∑ i : Fin n, ∑ j : Fin n, B i j * B j i := by
    have hinner (i : Fin n) :
        (∫ z : Fin n → ℝ, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            B i j * B k l * (z i * z j * (z k * z l)) ∂stdGaussVec n) =
        ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          B i j * B k l *
            ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
             (if i = k then 1 else 0) * (if j = l then 1 else 0) +
             (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun l _ => (hint_m i j k l).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        (hint_m i j k l).const_mul _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => (hint_m i j k l).const_mul _]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul, integral_quad_monomial_stdGaussVec]
    simp_rw [hinner, mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.trace, Matrix.diag_apply, sq,
        Finset.sum_mul_sum]
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
  rw [hsum]
  have hsym (i j : Fin n) : B i j = B j i := by
    have := congr_fun (congr_fun hB j) i
    simpa [Matrix.conjTranspose_apply] using this
  have htr : (B * B).trace = ∑ i : Fin n, ∑ j : Fin n, B i j * B j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have heq : ∑ i : Fin n, ∑ j : Fin n, B i j * B i j =
      ∑ i : Fin n, ∑ j : Fin n, B i j * B j i :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← hsym i j]
  rw [heq, htr]
  ring

/-! ## Multi-probe estimator and Chebyshev tail -/

/-- **Chebyshev tail of Gaussian Hutchinson** (variance `2 tr(B²)/m`). -/
theorem hutch_tail (n m : ℕ) (hm : 0 < m) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.IsHermitian) {s : ℝ} (hs : 0 < s) :
    stdGaussVecs m n {z | s ≤ |hutchEstimate B z - B.trace|} ≤
      ENNReal.ofReal (2 * (B * B).trace / (m * s ^ 2)) := by
  let μ := stdGaussVecs m n
  let q : (Fin n → ℝ) → ℝ := fun v => v ⬝ᵥ (B *ᵥ v)
  let X : Fin m → (Fin m → Fin n → ℝ) → ℝ := fun j z => q (z j)
  have hq_cont : Continuous q := by
    change Continuous fun v : Fin n → ℝ => v ⬝ᵥ (B *ᵥ v)
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hmp (j : Fin m) : MeasurePreserving (fun z : Fin m → Fin n → ℝ => z j) μ (stdGaussVec n) :=
    measurePreserving_eval (fun _ : Fin m => stdGaussVec n) j
  have hL2_X (j : Fin m) : MemLp (X j) 2 μ := by
    have h : MemLp q 2 (μ.map (fun z : Fin m → Fin n → ℝ => z j)) := by
      rw [(hmp j).map_eq]
      exact memLp_quadForm_stdGaussVec B
    exact (memLp_map_measure_iff hq_cont.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp h
  have hmean_X (j : Fin m) : ∫ z, X j z ∂μ = B.trace := by
    have hmap := integral_map (μ := μ) (φ := fun z : Fin m → Fin n → ℝ => z j) (f := q)
      (measurable_pi_apply j).aemeasurable hq_cont.aestronglyMeasurable
    rw [show ∫ z, X j z ∂μ = ∫ v, q v ∂μ.map (fun z : Fin m → Fin n → ℝ => z j) from hmap.symm,
      (hmp j).map_eq]
    exact integral_quadForm_stdGaussVec B
  have hvar_X (j : Fin m) : Var[X j; μ] = 2 * (B * B).trace := by
    rw [show Var[X j; μ] = Var[q; μ.map (fun z : Fin m → Fin n → ℝ => z j)] from
      (variance_map hq_cont.aestronglyMeasurable.aemeasurable
        (measurable_pi_apply j).aemeasurable).symm,
      (hmp j).map_eq]
    exact variance_quadForm_stdGaussVec B hB
  have hind_X : iIndepFun X μ :=
    (iIndepFun_pi (fun _ : Fin m => aemeasurable_id)).comp (fun _ => q) (fun _ => hq_cont.measurable)
  have hest : hutchEstimate B = fun z => (m : ℝ)⁻¹ * ∑ j : Fin m, X j z := by
    ext z
    simp [hutchEstimate, X, q, div_eq_inv_mul]
  have hL2_est : MemLp (hutchEstimate B) 2 μ := by
    rw [hest]
    exact (memLp_finsetSum _ fun j _ => hL2_X j).const_mul (m : ℝ)⁻¹
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmean_est : ∫ z, hutchEstimate B z ∂μ = B.trace := by
    rw [hest, integral_const_mul, integral_finsetSum _ fun j _ => (hL2_X j).integrable one_le_two]
    simp only [hmean_X, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  have hvar_est : Var[hutchEstimate B; μ] = 2 * (B * B).trace / m := by
    rw [hest, variance_const_mul]
    have hsum_var : Var[∑ j : Fin m, X j; μ] = ∑ j : Fin m, Var[X j; μ] := by
      have h := IndepFun.variance_sum (s := Finset.univ) (X := X) (μ := μ)
        (fun j _ => hL2_X j) (fun i _ j _ hij => hind_X.indepFun hij)
      simpa [Finset.sum_apply] using h
    rw [show (fun z => ∑ j : Fin m, X j z) = ∑ j : Fin m, X j by ext z; simp,
      hsum_var]
    simp only [hvar_X, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  have hcheb := meas_ge_le_variance_div_sq hL2_est hs
  rw [hmean_est, hvar_est, div_div] at hcheb
  exact hcheb

end

end DerezinskiEpperlyMeyer2602
