/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Catalogue

/-! Transfer every complex word to its unique exact support. No extra orientations of the same support are counted. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

def Realized (U : Finset H) :=
  ∃ z : H → ℂ, Word z ∧ (∃ s, z s ≠ 0) ∧ loc z = U

theorem realized_int {n : L → ℤ} (hne : ∃ s, zband n s ≠ 0) :
    Realized (marked (zband n)) := by
  refine ⟨_,int_word n,?_,?_⟩
  · obtain ⟨s,hs⟩ := hne
    exact ⟨s,by exact_mod_cast hs⟩
  · ext u
    simp [mem_loc,mem_marked]

theorem collisions {U : Finset H} (h : Realized U) : ¬Separates U := by
  obtain ⟨z,hz,⟨s,hs⟩,rfl⟩ := h
  intro he
  exact hs (he z hz (fun i hi => not_ne_iff.mp fun hn => hi (mem_loc.mpr hn)) s)

theorem inside {U M : Finset H} (h : Realized U) (hm : U ⊆ M)
    (hc : M.card ≤ 23) {z : H → ℂ} (hz : Word z) (hne : ∃ s, z s ≠ 0)
    (hl : loc z ⊆ M) : U ⊆ loc z := by
  obtain ⟨f,hf,_,rfl⟩ := h
  obtain ⟨s,hs⟩ := hne
  intro t ht
  by_contra ho
  have eq := proportional23 hc hf hz
    (fun i hi => not_ne_iff.mp fun h => hi (hm (mem_loc.mpr h)))
    (fun i hi => not_ne_iff.mp fun h => hi (hl (mem_loc.mpr h))) t s
  rw [show z t = 0 from not_ne_iff.mp fun hn => ho (mem_loc.mpr hn),mul_zero] at eq
  exact mul_ne_zero (mem_loc.mp ht) hs eq

theorem same_support {S T M : Finset H} (hs : Realized S) (ht : Realized T)
    (h1 : S ⊆ M) (h2 : T ⊆ M) (hc : M.card ≤ 23) : S = T := by
  have hS := hs
  have hT := ht
  obtain ⟨f,hf,hnf,rfl⟩ := hS
  obtain ⟨g,hg,hng,rfl⟩ := hT
  exact Subset.antisymm (inside hs h1 hc hg hng h2) (inside ht h2 hc hf hnf h1)

theorem every_loss {M : Finset H} (hn : ¬Separates M) :
    ∃ U, Realized U ∧ U ⊆ M := by
  unfold Separates at hn
  push Not at hn
  obtain ⟨z,hz,h0,s,hs⟩ := hn
  refine ⟨loc z,⟨z,hz,⟨s,hs⟩,rfl⟩,fun t ht => ?_⟩
  by_contra ho
  exact mem_loc.mp ht (h0 _ ho)

theorem minimality {U : Finset H} (hu : U.card ≤ 23) :
    Realized U ↔ ¬Separates U ∧ ∀ S : Finset H, S ⊂ U → Separates S := by
  constructor
  · refine fun h => ⟨collisions h,fun S hs => ?_⟩
    by_contra hn
    obtain ⟨V,hv,hvs⟩ := every_loss hn
    have he := same_support h hv Subset.rfl (hvs.trans hs.1) hu
    exact hs.2 (he.symm ▸ hvs)
  · rintro ⟨hn,h0⟩
    obtain ⟨V,hv,hvs⟩ := every_loss hn
    have he : V = U := Subset.antisymm hvs (by
      by_contra h
      exact collisions hv (h0 V ⟨hvs,h⟩))
    rwa [← he]

theorem small_int {U : Finset H} (hc : U.card ≤ 23) (h : Realized U) :
    ∃ n, (∃ s, zband n s ≠ 0) ∧ marked (zband n) = U := by
  obtain ⟨n,h0,F,_,hl,hf⟩ := sparse_integer_bound hc (collisions h)
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < F.card by omega)
  have he : ∃ s, zband n s ≠ 0 := ⟨s,by have := hf s hs;omega⟩
  refine ⟨n,he,same_support (realized_int he) h ?_ Subset.rfl hc⟩
  intro u hu
  by_contra ho
  exact mem_marked.mp hu (h0 u ho)

theorem twenty_exact {U : Finset H} : U ∈ twenty ↔
    Realized U ∧ 19 < U.card ∧ U.card ≤ 23 := by
  constructor
  · intro hu
    obtain ⟨_,_,hj⟩ := mem_biUnion.mp hu
    obtain ⟨hn,_,n,rfl⟩ := collection_facts hj
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (marked (zband n)).card by omega)
    exact ⟨realized_int ⟨s,mem_marked.mp hs⟩,by omega,by omega⟩
  · rintro ⟨hr,hl,hc⟩
    obtain ⟨n,hne,rfl⟩ := small_int hc hr
    have hn : count (zband n) ≤ 23 := by rw [count_support];exact hc
    obtain ⟨p,e,he,hp⟩ := folded hn hne
    obtain ⟨b,rfl⟩ : ∃ b, e = tone b := by
      rcases he with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    have hz : marked (zband n) = liftMask (p,b) (faceSupport (takeCoeffs p n)) :=
      (congrArg (fun a => marked (zband a)) (synth_take hp).symm).trans
        (synth_support (take_lawful p n) b)
    rw [hz,liftMask,card_image_of_injective _ (dec_injective _ _)] at hl hc
    exact mem_biUnion.mpr ⟨(p,b),mem_univ _,mem_image.mpr ⟨_,
      (shapes_iff p _).mpr ⟨hl,by omega,_,take_lawful p n,rfl⟩,hz.symm⟩⟩

theorem twenty_size {U : Finset H} (hu : U ∈ twenty) : U.card = 20 := by
  obtain ⟨_,_,hj⟩ := mem_biUnion.mp hu
  exact (collection_facts hj).1

theorem sixteen_exact {U : Finset H} : U ∈ bad16 ↔ Realized U ∧ U.card = 16 := by
  rw [exact16]
  constructor
  · rintro ⟨h,ht⟩
    have hn := (hidden_tile (M:=U) (by omega)).mpr ht
    refine ⟨(minimality (by omega)).mpr ⟨hn,fun S hs => small_separates ?_⟩,h⟩
    have := card_lt_card hs
    omega
  · rintro ⟨hr,hc⟩
    exact ⟨hc,(hidden_tile (by omega : U.card ≤ 19)).mp (collisions hr)⟩

theorem either_size {z : H → ℂ} (hw : Word z) (hne : ∃ s, z s ≠ 0)
    (h : (loc z).card ≤ 23) : (loc z).card = 16 ∨ (loc z).card = 20 := by
  rcases le_or_gt (loc z).card 19 with hc|hc
  · exact Or.inl (support_gap hw hne hc)
  exact Or.inr (twenty_size (twenty_exact.mpr ⟨⟨_,hw,hne,rfl⟩,hc,h⟩))

end AegisOmega.Transfer.Small
