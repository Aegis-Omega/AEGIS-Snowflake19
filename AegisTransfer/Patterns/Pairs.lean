/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Octants

/-! Each nonempty derivative has two equal-magnitude terms.
It is nonzero on 32 sites, including a crossing of the supplied normalization. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 185000
set_option maxRecDepth 22000

namespace Stars

theorem two {n : L → ℤ} (h : count (zband n) ≤ 19) {i : V}
    (ha : (active n i).Nonempty) :
    ∃ x y : L, x ≠ y ∧ active n i = {x,y} ∧ (n x = n y ∨ n x = -n y) := by
  have hz : ∃ s, diff n i s = 0 := by
    by_contra! h0
    have ht : count (diff n i) = 64 := by
      simp only [count,live,ite_eq_right (h0 _),sum_const,card_univ]
      simp [H]
    have := diff_size n i
    omega
  obtain ⟨s,hs⟩ := hz
  have hc : (active n i).card = 2 := by
    have h1 := at_most_two h i
    have h2 := card_pos.mpr ha
    by_contra hh
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (active n i).card = 1 by omega)
    have h3 := term_nonzero (show x ∈ active n i by simp [hx]) s
    rw [diff_sum,hx,sum_singleton] at hs
    rw [hs,mul_zero] at h3
    exact h3 rfl
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hc
  refine ⟨x,y,hxy,he,?_⟩
  rw [diff_sum,he,sum_pair hxy] at hs
  rcases wint_cases s (thin x) with a|a <;> rcases wint_cases s (thin y) with b|b <;>
    simp [term,a,b] at hs <;> omega

theorem on_pair {n : L → ℤ} {i : V} {x y : L}
    (hxy : x ≠ y) (he : active n i = {x,y}) (hn : n x = n y ∨ n x = -n y) (s : H) :
    diff n i s = 0 ∨ diff n i s = 2 * term n x s := by
  rw [diff_sum,he,sum_pair hxy]
  rcases wint_cases s (thin x) with a|a <;> rcases wint_cases s (thin y) with b|b <;>
    simp [term,a,b] <;> omega

theorem flip_pair {n : L → ℤ} (h : count (zband n) ≤ 19) {i : V} {x : L}
    (hx : x ∈ active n i) {j : V} (hj : ∀ y ∈ active n i, crosses j y ↔ x = y)
    (s : H) : live (diff n i s) + live (diff n i (flip j s)) = 1 := by
  obtain ⟨a,b,hab,he,hh⟩ := two h ⟨x,hx⟩
  have hd : diff n i s = 0 ∨ diff n i s = 2 * term n x s := by
    have hx' := hx
    simp only [he,mem_insert,mem_singleton] at hx'
    rcases hx' with rfl|rfl
    · exact on_pair hab he hh s
    · rw [pair_comm] at he
      exact on_pair hab.symm he (by omega) s
  rw [single_flip hx hj]
  have ht := term_nonzero hx s
  unfold live
  split <;> split <;> omega

theorem size32 {n : L → ℤ} (h : count (zband n) ≤ 19) {i : V}
    (ha : (active n i).Nonempty) : count (diff n i) = 32 := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨j,_,_,hj⟩ := isolate hx
  have hs := sum_congr (s₁:=univ) (s₂:=univ) rfl fun s _ => flip_pair h hx hj s
  rw [sum_add_distrib,sum_flip j (fun u => live (diff n i u))] at hs
  have h64 : (∑ _ : H, 1 : ℕ) = 64 := by simp [H]
  rw [h64] at hs
  unfold count
  omega

def marked (f : H → ℤ) := univ.filter fun t => f t ≠ 0

theorem mem_marked {f : H → ℤ} {s : H} : s ∈ marked f ↔ f s ≠ 0 := by
  simp [marked]

theorem touches {n : L → ℤ} (h : count (zband n) ≤ 19) {i : V}
    (ha : (active n i).Nonempty)
    {G : Finset H} (hg : 13 ≤ G.card) (hp : ∀ t ∈ G, zband n t = 4 ∨ zband n t = -4) :
    ∃ s, diff n i s = 4 ∨ diff n i s = -4 := by
  let S := marked (zband n)
  have hs : S.card ≤ 19 := by rwa [count_support] at h
  have hgs : G ⊆ S := fun s h => mem_marked.mpr (by rcases hp s h with h|h <;> omega)
  let R := univ.filter fun s => zband n (flip i s) ≠ 0
  have hr : R.card = S.card := by
    have hh := sum_flip i (fun t => live (zband n t))
    change count (fun t => zband n (flip i t)) = count (zband n) at hh
    rw [count_support,count_support] at hh
    exact hh
  by_contra! he
  have hu : marked (diff n i) ⊆ S \ G ∪ R := by
    intro s hd
    by_cases hq : zband n (flip i s) = 0
    · have hh := mem_marked.mp hd
      have hc := he s
      rw [diff,hq,sub_zero] at hh hc
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_marked.mpr hh,fun hsg => by
        rcases hp s hsg with h'|h' <;> omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hq⟩)
  have hle := (card_le_card hu).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hgs,hr] at hle
  have h32 : (marked (diff n i)).card = 32 := by
    change (univ.filter fun t => diff n i t ≠ 0).card = 32
    rw [← count_support,size32 h ha]
  omega

theorem step_values {n : L → ℤ} (h : count (zband n) ≤ 19)
    {G : Finset H} (hg : 13 ≤ G.card) (hp : ∀ t ∈ G, zband n t = 4 ∨ zband n t = -4)
    (i : V) (s : H) : diff n i s = 0 ∨ diff n i s = 4 ∨ diff n i s = -4 := by
  by_cases ha : (active n i).Nonempty
  · obtain ⟨x,y,hxy,he,hn⟩ := two h ha
    obtain ⟨t,ht⟩ := touches h ha hg hp
    have hx := on_pair hxy he hn t
    have hy := on_pair hxy he hn s
    rcases wint_cases t (thin x) with a|a <;> rcases wint_cases s (thin x) with b|b <;>
      simp only [term,a,b] at hx hy <;> omega
  · left
    rw [diff_sum,not_nonempty_iff_eq_empty.mp ha,sum_empty]

end Stars
end AegisOmega.Transfer
