/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Tables

/-! Lift the sign patterns to the sensor cube and count masks without overcounting planes. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

abbrev Chart := Dir × Bool

def liftMask (j : Chart) (S : Finset Face) := S.image (dec j.1 j.2)
def collection (j : Chart) := (shapes (wide j.1)).image (liftMask j)
def twenty := univ.biUnion collection

theorem shape_size {w : Bool} {S : Finset Face} (hs : S ∈ shapes w) :
    S.card = 20 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
  exact (mem_filter.mp hq).2.2

theorem lift_injective (j : Chart) : Function.Injective (liftMask j) := by
  intro S T h
  ext x
  have hi := dec_injective j.1 j.2
  have he (D : Finset Face) : dec j.1 j.2 x ∈ liftMask j D ↔ x ∈ D := by
    rw [liftMask,mem_image]
    constructor
    · rintro ⟨y,hy,hxy⟩
      rwa [← hi hxy]
    · exact fun hx => ⟨x,hx,rfl⟩
  rw [← he S,← he T,h]

theorem collection_size (j : Chart) : (collection j).card = if wide j.1 then 40 else 8 := by
  rw [collection,card_image_of_injective _ (lift_injective j),table_size]

theorem collection_facts {j : Chart} {M : Finset H} (hm : M ∈ collection j) :
    M.card = 20 ∧ (∀ s ∈ M, wint s (axis j.1) = tone j.2) ∧
    ∃ n : L → ℤ, marked (zband n) = M := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hm
  refine ⟨?_,?_,?_⟩
  · rw [liftMask,card_image_of_injective _ (dec_injective _ _),shape_size hS]
  · intro s hs
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs
    exact (decode_data _ _ _).1
  · obtain ⟨a,ha,rfl⟩ := ((shapes_iff _ _).mp hS).2.2
    exact ⟨synth j.1 j.2 a,synth_support ha _⟩

theorem transverse : ∀ p q : Dir, p ≠ q →
    ∃ v : H, wint v (axis p) = 1 ∧ wint v (axis q) = -1 := by
  decide

theorem uniqueness {j k : Chart} {M : Finset H}
    (hj : M ∈ collection j) (hk : M ∈ collection k) : j = k := by
  obtain ⟨hn,hp,_⟩ := collection_facts hj
  have hq := (collection_facts hk).2.1
  have he : j.1 = k.1 := by
    by_contra hne
    obtain ⟨v,hv,hv'⟩ := transverse _ _ hne
    have hd : Disjoint M (M.image (mix v)) := by
      refine disjoint_left.mpr fun s hs h => ?_
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      have hh := hq _ hs
      rw [wint_mix,hv',hq t ht] at hh
      have hu : tone k.2 = 1 ∨ tone k.2 = -1 := by unfold tone;split <;> simp
      omega
    have hi : M ∪ (M.image (mix v)) ⊆ univ.filter fun u => wint u (axis j.1) = tone j.2 := by
      intro u hu
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hu with hm|hm
      · exact hp _ hm
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
      rw [wint_mix,hv,one_mul,hp _ hw]
    have hh := card_le_card hi
    have ht : tone j.2 = 1 ∨ tone j.2 = -1 := by unfold tone;split <;> simp
    rw [card_union_of_disjoint hd,card_image_of_injective _ (show Function.Injective (mix v)
        from (translate v).injective),other_half _ ht,hn] at hh
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < M.card by omega)
  exact Prod.ext he (tones_fit _ _ ((hp u hu).symm.trans (by rw [he,hq _ hu])))

theorem twenty_count : twenty.card = 912 := by
  have hd : (↑(univ : Finset Chart) : Set Chart).PairwiseDisjoint collection := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij (uniqueness hi hj)
  rw [twenty,card_biUnion hd]
  simp_rw [collection_size]
  decide

end AegisOmega.Transfer.Small
