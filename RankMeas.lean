module

public import Setup
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # RankMeas: measurability of the rank of a sketch

The rank of a real matrix is lower semicontinuous (`{M | s ≤ rank M}` is open, since it is the
set where some `s` columns are linearly independent), so the rank of the matrix whose columns
are `v_1, …, v_K ∈ ℝⁿ` is a measurable function of `(v_1, …, v_K)`. This is needed for the
measurability of the output of the two-stage algorithm of Theorem 2.
-/

namespace DerezinskiEpperlyMeyer2602

open MeasureTheory

/-- The condition `s ≤ finrank (span (range v))` holds iff some `s` vectors among `v` are
linearly independent. -/
private lemma le_finrank_span_range_iff {n K s : ℕ} (v : Fin K → Fin n → ℝ) :
    s ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ↔
      ∃ e : Fin s ↪ Fin K, LinearIndependent ℝ (v ∘ e) := by
  constructor
  · intro hs
    obtain ⟨t, hsub, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range v)
    have ht_fin : t.Finite := (Set.finite_range v).subset hsub
    have : Fintype t := ht_fin.fintype
    have hcard : Fintype.card (Fin s) ≤ Fintype.card t := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ((↑) : t → Fin n → ℝ))) =
          Fintype.card t := finrank_span_eq_card hli
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan] at h1
      rw [Fintype.card_fin]
      omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hmem : ∀ i : Fin s, (f i : Fin n → ℝ) ∈ Set.range v := fun i => hsub (f i).2
    choose g hg using hmem
    have hg_inj : Function.Injective g := by
      intro i j hij
      apply f.injective
      apply Subtype.ext
      rw [← hg i, ← hg j, hij]
    refine ⟨⟨g, hg_inj⟩, ?_⟩
    have hcomp : v ∘ g = ((↑) : t → Fin n → ℝ) ∘ f := by
      ext i a
      exact congrFun (hg i) a
    change LinearIndependent ℝ (v ∘ g)
    rw [hcomp]
    exact hli.comp f f.injective
  · rintro ⟨e, hli⟩
    have h1 : s = Module.finrank ℝ (Submodule.span ℝ (Set.range (v ∘ e))) := by
      simpa using (finrank_span_eq_card hli).symm
    have hle : Submodule.span ℝ (Set.range (v ∘ e)) ≤ Submodule.span ℝ (Set.range v) :=
      Submodule.span_mono (Set.range_comp_subset_range e v)
    calc
      s = Module.finrank ℝ (Submodule.span ℝ (Set.range (v ∘ e))) := h1
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := Submodule.finrank_mono hle

/-- The superlevel set `{v | s ≤ rank [v_1 … v_K]}` is open in `(Fin K → Fin n → ℝ)`. -/
private lemma isOpen_le_rank_cols (n K s : ℕ) :
    IsOpen {v : Fin K → Fin n → ℝ | s ≤ (Matrix.of fun a k => v k a).rank} := by
  have heq : {v : Fin K → Fin n → ℝ | s ≤ (Matrix.of fun a k => v k a).rank} =
      ⋃ e : Fin s ↪ Fin K, {v : Fin K → Fin n → ℝ | LinearIndependent ℝ (v ∘ e)} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    have hrank : (Matrix.of fun a k => v k a).rank =
        Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
      rw [Matrix.rank_eq_finrank_span_cols]
      rfl
    rw [hrank, le_finrank_span_range_iff]
  rw [heq]
  refine isOpen_iUnion fun e => ?_
  have hcont : Continuous (fun v : Fin K → Fin n → ℝ => v ∘ e) :=
    continuous_pi fun i => continuous_apply (e i)
  exact isOpen_setOfPred_linearIndependent.preimage hcont

/-- The rank of the `n × K` matrix with columns `v k` is measurable in `v`. -/
theorem measurable_rank_cols (n K : ℕ) :
    Measurable (fun v : Fin K → Fin n → ℝ => (Matrix.of fun a k => v k a).rank) := by
  refine measurable_to_countable' fun s => ?_
  have heq : (fun v : Fin K → Fin n → ℝ => (Matrix.of fun a k => v k a).rank) ⁻¹' {s} =
      {v : Fin K → Fin n → ℝ | s ≤ (Matrix.of fun a k => v k a).rank} \
        {v : Fin K → Fin n → ℝ | s + 1 ≤ (Matrix.of fun a k => v k a).rank} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  rw [heq]
  exact (isOpen_le_rank_cols n K s).measurableSet.diff
    (isOpen_le_rank_cols n K (s + 1)).measurableSet

end DerezinskiEpperlyMeyer2602
