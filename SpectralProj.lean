module

public import Inapprox

@[expose] public section

/-! # SpectralProj: `p_{t+1}(A) = f_t(A)` is the orthogonal projection onto `range A`

For a real symmetric `A` with spectrum in `S_t^disc` (Part I, proof of Theorem 2):
* `rank_eq_traceFun`: `rank A = tr f_t(A) = #{i : λ_i(A) ≠ 0}`;
* `discPoly_eval_of_mem`, `discPoly_coeff_zero`, `discPoly_natDegree_le`: `p_{t+1}` interpolates
  `f_t` on `S_t^disc`, has zero constant term, and degree `≤ t + 1`;
* `discProj_isHermitian`, `discProj_mul_self`, `discProj_trace`: `P = p_{t+1}(A)` is a symmetric
  idempotent with `tr P = tr f_t(A)`.
-/

namespace DerezinskiEpperlyMeyer2602

open Polynomial

noncomputable section

/-- `p_{t+1}` interpolates `f_t` on `S_t^disc`: `p_{t+1}(0) = 0` and `p_{t+1}(λ_i) = 1`. -/
theorem discPoly_eval_of_mem (t : ℕ) (ht : 1 ≤ t) {x : ℝ} (hx : x ∈ discSet t) :
    (discPoly t).eval x = discFun t x := by
  rw [discPoly, discFun_eq_of_mem t ht hx]
  rcases hx with rfl | ⟨i, rfl⟩
  · simp [eval_prod]
  · have hpos : 0 < discNode t i :=
      lt_of_lt_of_le (discDelta_pos t ht) (discNode_mem_Icc t ht i).1
    have hne : discNode t i ≠ 0 := ne_of_gt hpos
    simp only [hne, ↓reduceIte, eval_sub, eval_one, eval_prod, eval_mul, eval_C, eval_X]
    have hprod : ∏ j : Fin (t + 1), (1 - (discNode t j)⁻¹ * discNode t i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by field_simp; ring)
    rw [hprod, sub_zero]

/-- `p_{t+1}` has zero constant term. -/
theorem discPoly_coeff_zero (t : ℕ) : (discPoly t).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, discPoly]
  simp [eval_prod]

/-- `deg p_{t+1} ≤ t + 1`. -/
theorem discPoly_natDegree_le (t : ℕ) : (discPoly t).natDegree ≤ t + 1 := by
  rw [discPoly]
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  rw [Polynomial.natDegree_one, Nat.zero_max]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm : ∀ i : Fin (t + 1), (1 - C (discNode t ↑i)⁻¹ * X).natDegree ≤ 1 := by
    intro i
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_one, Nat.zero_max]
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  calc
    ∑ i : Fin (t + 1), (1 - C (discNode t ↑i)⁻¹ * X).natDegree
        ≤ ∑ _i : Fin (t + 1), 1 := Finset.sum_le_sum (f := fun i : Fin (t + 1) =>
            (1 - C (discNode t ↑i)⁻¹ * X).natDegree) fun i _ => hterm i
    _ = t + 1 := by simp

/-- `rank A = tr f_t(A)` when the spectrum of `A` lies in `S_t^disc`. -/
theorem rank_eq_traceFun (t : ℕ) (ht : 1 ≤ t) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hS : ∀ i, hA.eigenvalues i ∈ discSet t) :
    (A.rank : ℝ) = traceFun (discFun t) A hA := by
  rw [hA.rank_eq_card_non_zero_eigs, traceFun]
  have hsum : ∑ i, discFun t (hA.eigenvalues i) =
      ∑ i, if hA.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [discFun_eq_of_mem t ht (hS i)]
    by_cases h : hA.eigenvalues i = 0 <;> simp [h]
  rw [hsum, Finset.sum_boole]
  congr 1
  rw [Fintype.card_subtype]

/-- Evaluating a real polynomial at a real diagonal matrix acts entrywise on the diagonal. -/
private lemma aeval_diagonal {n : ℕ} (d : Fin n → ℝ) (p : Polynomial ℝ) :
    aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i => p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, eval_add, Matrix.diagonal_add]
  | monomial k a =>
    simp only [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.diagonal_pow]
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]

/-- Spectral decomposition of `p(A)` for a real symmetric matrix `A`. -/
private lemma aeval_eq_spectral_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (p : Polynomial ℝ) :
    aeval A p =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i => p.eval (hA.eigenvalues i)) *
        star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  have hspec := hA.spectral_theorem
  change A = Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
    hA.eigenvectorUnitary (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) at hspec
  conv_lhs => rw [hspec]
  rw [Polynomial.aeval_algHom_apply]
  have hd : (RCLike.ofReal ∘ hA.eigenvalues : Fin n → ℝ) = hA.eigenvalues := rfl
  rw [hd, aeval_diagonal]
  rfl

/-- `P = p_{t+1}(A)` is symmetric. -/
theorem discProj_isHermitian (t : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) : (aeval A (discPoly t)).IsHermitian := by
  rw [aeval_eq_spectral_diagonal A hA (discPoly t), Matrix.IsHermitian]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    star_trivial, Matrix.mul_assoc]

/-- `P = p_{t+1}(A)` is idempotent. -/
theorem discProj_mul_self (t : ℕ) (ht : 1 ≤ t) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hS : ∀ i, hA.eigenvalues i ∈ discSet t) :
    aeval A (discPoly t) * aeval A (discPoly t) = aeval A (discPoly t) := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set d : Fin n → ℝ := fun i => (discPoly t).eval (hA.eigenvalues i)
  have hP : aeval A (discPoly t) = U * Matrix.diagonal d * star U :=
    aeval_eq_spectral_diagonal A hA (discPoly t)
  have hU : star U * U = 1 := by
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hd2 : d * d = d := by
    ext i
    simp only [Pi.mul_apply, d, discPoly_eval_of_mem t ht (hS i), discFun]
    split_ifs <;> norm_num
  rw [hP]
  calc
    U * Matrix.diagonal d * star U * (U * Matrix.diagonal d * star U)
        = U * Matrix.diagonal d * (star U * U) * Matrix.diagonal d * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * star U := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (d * d) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          rfl
    _ = U * Matrix.diagonal d * star U := by
          rw [hd2]

/-- `tr P = tr f_t(A)`. -/
theorem discProj_trace (t : ℕ) (ht : 1 ≤ t) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hS : ∀ i, hA.eigenvalues i ∈ discSet t) :
    (aeval A (discPoly t)).trace = traceFun (discFun t) A hA := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set d : Fin n → ℝ := fun i => (discPoly t).eval (hA.eigenvalues i)
  have hP : aeval A (discPoly t) = U * Matrix.diagonal d * star U :=
    aeval_eq_spectral_diagonal A hA (discPoly t)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hP, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal, traceFun]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact discPoly_eval_of_mem t ht (hS i)

end

end DerezinskiEpperlyMeyer2602
