module

public import Setup
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! # GaussRank: exact Gaussian sketch rank recovery (Part I, Lemma 2.1)

For every `n, K ≥ 0` and every real `n × n` matrix `A`, if `G ∈ ℝ^{n×K}` has i.i.d. `N(0,1)`
entries then `rank(A G) = min(rank A, K)` almost surely (Lemma 2.1). Here `G` is encoded by
its `K` columns `g : Fin K → Fin n → ℝ`, `G a k = g k a`, drawn from `stdGaussVecs K n`.

## Proof outline
1. `ae_eval_ne_zero_fin`: a nonzero multivariate polynomial in `N` i.i.d. atomless real random
   variables is almost surely nonzero (by induction on `N`, slicing off the first coordinate).
2. `ae_eval_ne_zero_nested`: the same for a product of two nested `Measure.pi` distributions
   `Fin K → Fin n → ℝ`, obtained from `ae_eval_ne_zero_fin` by reindexing `Fin K × Fin n ≃ Fin (K * n)`
   and uncurrying.
3. `isUnit_transpose_mul_self_det_iff_rank`: for a real `n × q` matrix `M`,
   `(Mᵀ * M).det ≠ 0 ↔ M.rank = q`.
4. `exists_rank_mul_eq`: for `q ≤ A.rank`, there exists `Z : Matrix (Fin n) (Fin q) ℝ` with
   `(A * Z).rank = q`.
5. `lemma2_1`: apply step 2 to the Gram determinant polynomial of `A * G * E`, where `E` selects
   the first `q = min A.rank K` columns of `G`, and witness nonvanishing via `G = Z * Eᵀ`.
-/

namespace DerezinskiEpperlyMeyer2602

open MeasureTheory ProbabilityTheory
open scoped Matrix

private lemma nullSingletonClass_gaussianReal_std :
    NullSingletonClass (gaussianReal 0 1) := by
  have hac : gaussianReal 0 1 ≪ (volume : Measure ℝ) :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero
  exact ⟨fun x => hac (measure_singleton x)⟩

private theorem ae_eval_ne_zero_fin {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∀ (N : ℕ) (f : MvPolynomial (Fin N) ℝ), f ≠ 0 →
      ∀ᵐ x ∂Measure.pi (fun _ : Fin N => ν), MvPolynomial.eval x f ≠ 0 := by
  intro N
  induction N with
  | zero =>
    intro f hf
    refine Filter.Eventually.of_forall fun x hx => hf ?_
    apply MvPolynomial.funext
    intro y
    have hy : y = x := Subsingleton.elim _ _
    subst hy
    simpa using hx
  | succ N ih =>
    intro f hf
    set g := MvPolynomial.finSuccEquiv ℝ N f with hg
    have hg0 : g ≠ 0 := by
      intro h; apply hf
      exact (MvPolynomial.finSuccEquiv ℝ N).injective (by rw [← hg, h, map_zero])
    have hih := ih g.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hg0)
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => ν) 0
    let T : Set (ℝ × (Fin N → ℝ)) :=
      {q | MvPolynomial.eval (Fin.cons q.1 q.2 : Fin (N + 1) → ℝ) f = 0}
    have hT : MeasurableSet T := by
      have hcont : Continuous fun q : ℝ × (Fin N → ℝ) =>
          MvPolynomial.eval (Fin.cons q.1 q.2 : Fin (N + 1) → ℝ) f := by
        apply (MvPolynomial.continuous_eval f).comp
        refine continuous_pi fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using continuous_fst
        · simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd
      exact hcont.measurable (measurableSet_singleton 0)
    have hpre : MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 ⁻¹' T =
        {x | MvPolynomial.eval x f = 0} := by
      ext x
      have hx : (Fin.cons (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x).1
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x).2 : Fin (N + 1) → ℝ) = x := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [MeasurableEquiv.piFinSuccAbove_apply]
        · simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
      simp only [Set.mem_preimage, T, Set.mem_ofPred_eq]
      rw [hx]
    rw [← hpre, hmp.measure_preimage hT.nullMeasurableSet, Measure.prod_apply_symm hT]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hih] with s hs
    have hpoly : Polynomial.map (MvPolynomial.eval s) g ≠ 0 := by
      intro h0
      apply hs
      have := congrArg (fun q => q.coeff g.natDegree) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact this
    have hfin : ((fun y => (y, s)) ⁻¹' T).Finite := by
      refine (Polynomial.roots
        (Polynomial.map (MvPolynomial.eval s) g)).toFinset.finite_toSet.subset ?_
      intro y hy
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, MvPolynomial.eval_eq_eval_mv_eval']
        at hy
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly,
        Polynomial.IsRoot.def]
      exact hy
    simpa using hfin.measure_zero ν

private theorem ae_eval_ne_zero_of_ne_zero {ι : Type*} [Fintype ι] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] {f : MvPolynomial ι ℝ} (hf : f ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : ι => ν), MvPolynomial.eval x f ≠ 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hg : MvPolynomial.rename e f ≠ 0 := by
    intro h; apply hf
    exact MvPolynomial.rename_injective e e.injective (by rw [h, map_zero])
  have h := ae_eval_ne_zero_fin (ν := ν) _ _ hg
  have hmp := measurePreserving_arrowCongr' (fun _ : Fin (Fintype.card ι) => ν)
    (fun _ : ι => ν) e.symm (MeasurableEquiv.refl ℝ) fun _ => MeasurePreserving.id _
  have hmeas : MeasurableSet {x : ι → ℝ | MvPolynomial.eval x f ≠ 0} :=
    ((MvPolynomial.continuous_eval f).measurable (measurableSet_singleton 0)).compl
  rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hmeas]
  filter_upwards [h] with y hy
  rw [MvPolynomial.eval_rename] at hy
  exact hy

private theorem measurePreserving_uncurry_stdGaussVecs (K n : ℕ) :
    MeasurePreserving (Function.uncurry : (Fin K → Fin n → ℝ) → (Fin K × Fin n → ℝ))
      (stdGaussVecs K n) (Measure.pi fun _ : Fin K × Fin n => gaussianReal 0 1) := by
  have hmeas : Measurable (Function.uncurry : (Fin K → Fin n → ℝ) → (Fin K × Fin n → ℝ)) :=
    measurable_pi_iff.mpr fun p : Fin K × Fin n =>
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : Function.uncurry ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun k : Fin K => Set.univ.pi (fun a : Fin n => s (k, a))) := by
    ext g; simp [Function.uncurry]
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : Fin K × Fin n => gaussianReal 0 1 (s p))).symm

private lemma transpose_mul_self_det_ne_zero_iff_rank {n q : ℕ}
    (M : Matrix (Fin n) (Fin q) ℝ) :
    (Mᵀ * M).det ≠ 0 ↔ M.rank = q := by
  have hker : ∀ x : Fin q → ℝ, (Mᵀ * M).mulVec x = 0 ↔ M.mulVec x = 0 := fun x => by
    constructor
    · intro h
      have hdot : (M.mulVec x) ⬝ᵥ (M.mulVec x) = 0 := by
        calc (M.mulVec x) ⬝ᵥ (M.mulVec x)
            = (M.mulVec x) ᵥ* M ⬝ᵥ x := Matrix.dotProduct_mulVec (M.mulVec x) M x
          _ = Mᵀ.mulVec (M.mulVec x) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
          _ = (Mᵀ * M).mulVec x ⬝ᵥ x := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h, zero_dotProduct]
      ext i
      have hsum : ∑ j : Fin n, (M.mulVec x j) ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (M.mulVec x j))).mp
        hsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    · intro h
      rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have hrank_iff_inj : M.rank = q ↔ Function.Injective M.mulVecLin := by
    have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at hdim
    constructor
    · intro hr
      have hk : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by
        change Module.finrank ℝ (LinearMap.range M.mulVecLin) = q at hr
        omega
      rw [Submodule.finrank_eq_zero] at hk
      exact LinearMap.ker_eq_bot.mp hk
    · intro hinj
      have hk : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by
        rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
      change Module.finrank ℝ (LinearMap.range M.mulVecLin) = q
      omega
  rw [hrank_iff_inj]
  have hdet_iff_inj : (Mᵀ * M).det ≠ 0 ↔ Function.Injective (Mᵀ * M).mulVecLin := by
    constructor
    · intro hdet x y hxy
      change (Mᵀ * M).mulVec x = (Mᵀ * M).mulVec y at hxy
      have hsub : (Mᵀ * M).mulVec (x - y) = 0 := by
        rw [Matrix.mulVec_sub, hxy, sub_self]
      have : x - y = 0 := by
        calc x - y = (1 : Matrix (Fin q) (Fin q) ℝ).mulVec (x - y) := by simp
          _ = ((Mᵀ * M)⁻¹ * (Mᵀ * M)).mulVec (x - y) := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
          _ = (Mᵀ * M)⁻¹.mulVec ((Mᵀ * M).mulVec (x - y)) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hsub, Matrix.mulVec_zero]
      exact sub_eq_zero.mp this
    · intro hinj hdet
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      apply hv0
      apply hinj
      change (Mᵀ * M).mulVec v = (Mᵀ * M).mulVec 0
      rw [hv, Matrix.mulVec_zero]
  rw [hdet_iff_inj]
  constructor
  · intro hinj x y hxy
    apply hinj
    change (Mᵀ * M).mulVec x = (Mᵀ * M).mulVec y
    have hxy' : M.mulVec x = M.mulVec y := hxy
    have hsub : (Mᵀ * M).mulVec (x - y) = 0 :=
      (hker (x - y)).mpr (by rw [Matrix.mulVec_sub, hxy', sub_self])
    exact sub_eq_zero.mp (by rw [← Matrix.mulVec_sub]; exact hsub)
  · intro hinj x y hxy
    apply hinj
    change M.mulVec x = M.mulVec y
    have hxy' : (Mᵀ * M).mulVec x = (Mᵀ * M).mulVec y := hxy
    have hsub : M.mulVec (x - y) = 0 :=
      (hker (x - y)).mp (by rw [Matrix.mulVec_sub, hxy', sub_self])
    exact sub_eq_zero.mp (by rw [← Matrix.mulVec_sub]; exact hsub)

private theorem exists_rank_mul_eq {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hq : q ≤ A.rank) : ∃ Z : Matrix (Fin n) (Fin q) ℝ, (A * Z).rank = q := by
  let b : Module.Basis (Fin A.rank) ℝ (LinearMap.range A.mulVecLin) :=
    Module.finBasis ℝ (LinearMap.range A.mulVecLin)
  let e : Fin q ↪ Fin A.rank := Fin.castLEEmb hq
  have hpre : ∀ i : Fin A.rank, ∃ z : Fin n → ℝ, A *ᵥ z = (b i : Fin n → ℝ) :=
    fun i => (b i).property
  choose z hz using hpre
  let Z : Matrix (Fin n) (Fin q) ℝ := Matrix.of fun i j => z (e j) i
  have hli : LinearIndependent ℝ (fun j : Fin q => (b (e j) : Fin n → ℝ)) :=
    (b.linearIndependent.map' (LinearMap.range A.mulVecLin).subtype
      (Submodule.ker_subtype _)).comp e e.injective
  have hrow : ((A * Z)ᵀ).row = fun j => A *ᵥ z (e j) := rfl
  have hliRow : LinearIndependent ℝ ((A * Z)ᵀ).row := by
    rw [hrow]
    simpa only [hz] using hli
  refine ⟨Z, ?_⟩
  simpa only [Matrix.rank_transpose, Fintype.card_fin] using hliRow.rank_matrix

private theorem eval_det_gram {n K q : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (E : Matrix (Fin K) (Fin q) ℝ)
    (g : Fin K → Fin n → ℝ) :
    let X : Matrix (Fin n) (Fin K) (MvPolynomial (Fin K × Fin n) ℝ) :=
      Matrix.of fun a k => MvPolynomial.X (k, a)
    let Y := A.map MvPolynomial.C * X * E.map MvPolynomial.C
    MvPolynomial.eval (Function.uncurry g) (Yᵀ * Y).det =
      ((A * Matrix.of (fun a k => g k a) * E)ᵀ *
        (A * Matrix.of (fun a k => g k a) * E)).det := by
  intro X Y
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  simp only [Y, Matrix.map_mul, Matrix.transpose_map]
  have hA : (A.map MvPolynomial.C).map (MvPolynomial.eval (Function.uncurry g)) = A := by
    ext i j; simp
  have hE : (E.map MvPolynomial.C).map (MvPolynomial.eval (Function.uncurry g)) = E := by
    ext i j; simp
  have hX : X.map (MvPolynomial.eval (Function.uncurry g)) = Matrix.of (fun a k => g k a) := by
    ext a k; simp [X]
  rw [hA, hE, hX]

/-- **Lemma 2.1** (exact Gaussian sketch rank recovery). -/
theorem lemma2_1 (n K : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ᵐ g ∂(stdGaussVecs K n), (A * Matrix.of (fun a k => g k a)).rank = min A.rank K := by
  set q := min A.rank K
  obtain ⟨Z, hZ⟩ := exists_rank_mul_eq A (min_le_left A.rank K)
  let c : Fin q ↪ Fin K := Fin.castLEEmb (min_le_right A.rank K)
  let E : Matrix (Fin K) (Fin q) ℝ := (1 : Matrix (Fin K) (Fin K) ℝ).submatrix id c
  have hEE : Eᵀ * E = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    simp [c, eq_comm]
  let X : Matrix (Fin n) (Fin K) (MvPolynomial (Fin K × Fin n) ℝ) :=
    Matrix.of fun a k => MvPolynomial.X (k, a)
  let Y := A.map MvPolynomial.C * X * E.map MvPolynomial.C
  have hp : (Yᵀ * Y).det ≠ 0 := by
    intro h0
    let gZ : Fin K → Fin n → ℝ := fun k a => (Z * Eᵀ) a k
    have h := eval_det_gram A E gZ
    dsimp only at h
    rw [h0, map_zero] at h
    have hmat : Matrix.of (fun a k => gZ k a) = Z * Eᵀ := by
      ext a k; rfl
    rw [hmat, Matrix.mul_assoc A, Matrix.mul_assoc Z, hEE, Matrix.mul_one] at h
    have hne : ((A * Z)ᵀ * (A * Z)).det ≠ 0 :=
      (transpose_mul_self_det_ne_zero_iff_rank (A * Z)).mpr hZ
    exact hne h.symm
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal_std
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin K × Fin n => gaussianReal 0 1),
      MvPolynomial.eval x (Yᵀ * Y).det ≠ 0 :=
    ae_eval_ne_zero_of_ne_zero hp
  have hmp := measurePreserving_uncurry_stdGaussVecs K n
  have hae' : ∀ᵐ g ∂(stdGaussVecs K n),
      MvPolynomial.eval (Function.uncurry g) (Yᵀ * Y).det ≠ 0 := by
    rw [← hmp.map_eq] at hae
    exact ae_of_ae_map hmp.measurable.aemeasurable hae
  filter_upwards [hae'] with g hg
  have hg' := eval_det_gram A E g
  dsimp only at hg'
  rw [hg'] at hg
  have hrank : (A * Matrix.of (fun a k => g k a) * E).rank = q :=
    (transpose_mul_self_det_ne_zero_iff_rank _).mp hg
  refine le_antisymm (le_min (Matrix.rank_mul_le_left _ _) ?_) ?_
  · simpa only [Fintype.card_fin] using
      Matrix.rank_le_card_width (A * Matrix.of (fun a k => g k a))
  · rw [← hrank]
    exact Matrix.rank_mul_le_left _ _

end DerezinskiEpperlyMeyer2602

