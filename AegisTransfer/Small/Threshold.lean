/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Enumeration
public import AegisTransfer.Patterns.TwentyTwo

/-! The cutoff of 23 is forced by a real pair of existing witnesses. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

theorem pivot_kernel {M : Finset H} {p : H} {z : H → ℂ} (h : lone M p z) :
    Realized (loc z) ∧ loc z ⊆ insert p M ∧ p ∈ loc z := by
  refine ⟨⟨z,h.2.2.1,⟨p,h.2.1⟩,rfl⟩,?_,mem_loc.mpr h.2.1⟩
  intro s hs
  by_contra ho
  simp only [mem_insert,not_or] at ho
  exact mem_loc.mp hs (h.2.2.2 _ ho.2 ho.1)

theorem first_overlap :
    ∃ M S T : Finset H, M.card = 24 ∧ S ⊆ M ∧ T ⊆ M ∧ S ≠ T ∧
      (¬Separates S ∧ ∀ B : Finset H, B ⊂ S → Separates B) ∧
      (¬Separates T ∧ ∀ B : Finset H, B ⊂ T → Separates B) := by
  obtain ⟨hc,hp,hq,ha,hb⟩ := two_pairs
  obtain ⟨hs,hs',hm⟩ := pivot_kernel (lone_pair hp ha)
  obtain ⟨ht,ht',_⟩ := pivot_kernel (lone_pair hq hb)
  have h1 : (insert (4:H) twentyTwo).card = 23 := by rw [card_insert_of_notMem hp,hc]
  have h2 : (insert (2:H) twentyTwo).card = 23 := by rw [card_insert_of_notMem hq,hc]
  have ho : (4:H) ∉ insert (2:H) twentyTwo := by rw [mem_insert];simp [hp]
  refine ⟨insert 4 (insert 2 twentyTwo),_,_,?_,hs'.trans ?_,ht'.trans (subset_insert _ _),?_,
    (minimality ((card_le_card hs').trans h1.le)).mp hs,
    (minimality ((card_le_card ht').trans h2.le)).mp ht⟩
  · rw [card_insert_of_notMem ho,h2]
  · exact insert_subset_insert _ (subset_insert _ _)
  · intro he
    exact ho (ht' (he ▸ hm))

theorem totals : (failures 20).card = 55261632 ∧
    (failures 21).card = 486334464 ∧
    (failures 22).card = 3485972160 ∧
    (failures 23).card = 20922734976 := by
  exact ⟨(all_counts 0 (by decide)).trans (by decide),
    (all_counts 1 (by decide)).trans (by decide),
    (all_counts 2 (by decide)).trans (by decide),
    (all_counts 3 (by decide)).trans (by decide)⟩

end AegisOmega.Transfer.Small
