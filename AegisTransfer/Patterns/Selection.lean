/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Discriminant

/-! Selecting nineteen visible scalar rows before testing the lift. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 580000
set_option maxRecDepth 22000

namespace Response
open Matrix Module
open scoped ComplexOrder

def signs (v : L → H) : Matrix L L ℤ := Matrix.of fun i j => wint (v i) (thin j)

theorem selected {M : Finset H} (hm : Separates M) :
    ∃ v : L → H, (∀ i, v i ∉ M) ∧ Function.Injective v ∧ (signs v).det ≠ 0 := by
  classical
  let A : Matrix {s : H // s ∉ M} L ℂ := Matrix.of fun s x => (W s.val (thin x):ℂ)
  have hinj : Function.Injective A.mulVec := by
    intro u v eq
    have hz : ∀ s ∉ M, wave (u-v) s = 0 := by
      intro s hs
      exact congrFun ((A.mulVec_sub u v).trans (sub_eq_zero.mpr eq)) ⟨s,hs⟩
    have hw := hm _ ⟨u-v,rfl⟩ hz
    apply sub_eq_zero.mp
    have he : view ∅ (u-v) = view ∅ 0 := by
      funext s
      have h : wave (u-v) s = 8 * view ∅ (u-v) s := by
        simp only [wave,view,coef,notMem_empty,↓reduceIte,Complex.ofReal_div,
          Complex.ofReal_ofNat,mul_sum]
        exact sum_congr rfl fun x _ => by ring
      rw [hw] at h
      simpa [view] using (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
    exact (rebuild_view (M:=∅) (by simp) (u-v)).symm.trans
      ((congrArg (rebuild ∅ (by simp)) he).trans (rebuild_view _ 0))
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range A.row) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [A.finrank_span_range_row,← A.finrank_span_range_col,finrank_pi]
    exact finrank_span_eq_card (Matrix.mulVec_injective_iff.mp hinj)
  suffices aux : ∃ w : L → {s : H // s ∉ M}, LinearIndependent ℂ (A.row ∘ w) by
    obtain ⟨w,hw⟩ := aux
    let v := fun i => (w i).val
    refine ⟨v,fun i => (w i).property,fun i j eq => hw.injective (by
      change A.row (w i) = A.row (w j); rw [Subtype.ext eq]),?_⟩
    have hu : IsUnit ((signs v).map (algebraMap ℤ ℂ)) := by
      rw [← Matrix.vecMul_injective_iff_isUnit,Matrix.vecMul_injective_iff]
      have ha : ((signs v).map (algebraMap ℤ ℂ)).row = A.row ∘ w := by
        funext i j
        simp [Matrix.row,signs,A,v,Function.comp,← wint_real]
      rw [ha]
      exact hw
    rw [Matrix.isUnit_iff_isUnit_det] at hu
    intro h
    have he := (algebraMap ℤ ℂ).map_det (signs v)
    rw [h,map_zero,RingHom.mapMatrix_apply] at he
    exact hu.ne_zero he.symm
  have get {ι : Type} (b : Basis ι ℂ (L → ℂ)) (hb : Set.range b ⊆ Set.range A.row) :
      ∃ w : L → {s : H // s ∉ M}, LinearIndependent ℂ (A.row ∘ w) := by
    let _ := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℂ _)
    let _ := Fintype.ofFinite ι
    let e : L ≃ ι := Fintype.equivOfCardEq ((finrank_pi ℂ).symm.trans (finrank_eq_card_basis b))
    choose w hw using fun i => show ∃ j, A.row j = b (e i) from hb (Set.mem_range_self _)
    refine ⟨w,?_⟩
    rw [show A.row ∘ w = b ∘ e from funext hw]
    exact b.linearIndependent.comp _ e.injective
  exact get (Basis.ofSpan hs) (Basis.ofSpan_subset hs)

end Response
end AegisOmega.Transfer

