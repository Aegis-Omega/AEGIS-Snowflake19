/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Incidence

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

/-- Injectivity of the restricted raw Walsh matrix, before acting on tensors. -/
def Separates (M : Finset H) :=
  ∀ z, Word z → (∀ i ∉ M, z i = 0) → ∀ i, z i = 0

theorem small_separates {M : Finset H} (hm : M.card ≤ 15) : Separates M :=
  fun _ h => word_zero h hm

theorem separates_eq {M : Finset H} (hm : Separates M) {z w : H → ℂ}
    (hz : Word z) (hw : Word w) (h : ∀ i ∉ M, z i = w i) : ∀ i, z i = w i := by
  have he := hm _ (word_mul_sub hz hw 1 1) (fun i hi => by rw [h i hi,sub_self])
  simpa [sub_eq_zero] using he

theorem lone_many {M : Finset H} {s : H} {z : H → ℂ} (h : lone M s z) :
    ∃ k : ℂ, k ≠ 0 ∧ ∃ G : Finset H, G ⊆ insert s M ∧ 31 ≤ M.card + G.card ∧
      ∀ t ∈ G, z t = k ∨ z t = -k := by
  have h0 (i : H) (hi : i ∉ insert s M) : z i = 0 := by
    simp only [mem_insert,not_or] at hi
    exact h.2.2.2 i hi.2 hi.1
  obtain ⟨k,hk,G,hG,hs,he⟩ := many_signs h.2.2.1 h0 ⟨s,h.2.1⟩
  rw [card_insert_of_notMem h.1] at hs
  exact ⟨k,hk,G,hG,by omega,he⟩

/-- Two distinct visible singletons would allow a combination supported
on at most 15 points. The argument uses only the two almost minimal words. -/
theorem one_pivot {M : Finset H} (hm : M.card ≤ 17) {s t : H} {z w : H → ℂ}
    (h : lone M s z) (g : lone M t w) : s = t := by
  classical
  by_contra hst
  obtain ⟨a,_,G,hG,hg,hz⟩ := lone_many h
  obtain ⟨b,hb,K,hK,hk,hw⟩ := lone_many g
  let U := insert s (insert t M)
  have hU : U.card ≤ 19 := by
    have := card_insert_le t M
    have h' := card_insert_le s (insert t M)
    change (insert s (insert t M)).card ≤ 19
    omega
  have hGU : G ⊆ U := hG.trans (insert_subset_insert s (subset_insert t M))
  have hKU : K ⊆ U := hK.trans (subset_insert s _)
  have hi : 9 ≤ (G ∩ K).card := by
    have := card_union_add_card_inter G K
    have h1 := card_le_card (union_subset hGU hKU)
    omega
  let P := (G ∩ K).filter fun i => b * z i = a * w i
  let N := (G ∩ K).filter fun i => b * z i = -a * w i
  have hj : G ∩ K ⊆ P ∪ N := by
    intro i hh
    rcases mem_inter.mp hh with ⟨hi',hi''⟩
    simp only [P,N,mem_union,mem_filter,hh,true_and]
    rcases hz i hi' with h1|h1 <;> rcases hw i hi'' with h2|h2 <;>
      simp [h1,h2,mul_comm a b]
  have elim (c : ℂ) (Q : Finset H) (hq : Q ⊆ U) (he : ∀ i ∈ Q, b * z i = c * w i) :
      Q.card ≤ 3 := by
    by_contra! hn
    have hsize : (U \ Q).card ≤ 15 := by rw [card_sdiff_of_subset hq]; omega
    have hu : ∀ i ∉ U \ Q, b * z i - c * w i = 0 := by
      intro i hn'
      by_cases hq' : i ∈ Q
      · exact sub_eq_zero.mpr (he i hq')
      have hni : i ∉ U := fun hh => hn' (mem_sdiff.mpr ⟨hh,hq'⟩)
      simp only [U,mem_insert,not_or] at hni
      rw [h.2.2.2 i hni.2.2 hni.1,g.2.2.2 i hni.2.2 hni.2.1,mul_zero,mul_zero,sub_zero]
    have hv := word_zero (word_mul_sub h.2.2.1 g.2.2.1 b c) hsize hu s
    rw [g.2.2.2 s h.1 hst,mul_zero,sub_zero] at hv
    exact mul_ne_zero hb h.2.1 hv
  have hq : G ∩ K ⊆ U := (inter_subset_left).trans hGU
  have hp := elim a P ((filter_subset _ _).trans hq) (fun _ i => (mem_filter.mp i).2)
  have hn := elim (-a) N ((filter_subset _ _).trans hq) (fun _ i => (mem_filter.mp i).2)
  have := (card_le_card hj).trans (card_union_le P N)
  omega

end AegisOmega.Transfer
