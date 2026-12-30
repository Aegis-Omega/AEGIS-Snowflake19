/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Limits

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

/-- Count how often translations of a fixed finite shape hit a mask. -/
def hits (A S : Finset H) (s : H) := A.filter fun a => mix a s ∈ S

theorem hits_total (A S : Finset H) :
    ∑ s, (hits A S s).card = A.card * S.card := by
  have one (a : H) : ∑ s : H, (if mix a s ∈ S then 1 else 0 : ℕ) = S.card := by
    have hh := Equiv.sum_comp (translate a) (fun i => if i ∈ S then 1 else 0 : H → ℕ)
    change ∑ s : H, (if mix a s ∈ S then 1 else 0 : ℕ) = ∑ s : H, (if s ∈ S then 1 else 0 : ℕ) at hh
    rw [hh]
    simp
  have eq (s : H) : (hits A S s).card = ∑ a ∈ A, (if mix a s ∈ S then 1 else 0 : ℕ) := by
    simp [hits]
  simp only [eq]
  rw [sum_comm]
  simp only [one, sum_const, smul_eq_mul]

/-- For a nonzero word on m positions at least 32−m entries have
one fixed nonzero value up to sign. This covers near-minimal words too. -/
theorem many_signs {z : H → ℂ} (hw : Word z) {S : Finset H}
    (hs : ∀ i ∉ S, z i = 0) (hn : ∃ i, z i ≠ 0) :
    ∃ k : ℂ, k ≠ 0 ∧ ∃ G : Finset H, G ⊆ S ∧ 32 ≤ S.card + G.card ∧
      ∀ t ∈ G, z t = k ∨ z t = -k := by
  classical
  obtain ⟨i,hi⟩ := hn
  obtain ⟨v,rfl⟩ := hw
  let T := univ.filter (fun y => v y ≠ 0)
  have ht : T.Nonempty := by
    by_contra hu
    exact hi (sum_eq_zero fun y _ => mul_eq_zero_of_right _ (by
      by_contra hy
      exact hu ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩))
  obtain ⟨x,hx,hmin⟩ := exists_min_image T fee ht
  have hp (y : L) (hy : y ∈ (above x).erase x) : v y = 0 := by
    by_contra h
    exact (neighbours_lt hy).not_ge (hmin y (mem_filter.mpr ⟨mem_univ y,h⟩))
  let k : ℂ := (square x).card * v x
  have hk : k ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (square_card x).ne')
    (mem_filter.mp hx).2
  let G := S.filter fun t => wave v t = k ∨ wave v t = -k
  refine ⟨k,hk,G,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have atLeast (s : H) : 2 ≤ (hits (square x) S s).card + (hits (square x) G s).card := by
    let P := hits (square x) S s
    have h : ∑ d ∈ P, (W (mix d s) (thin x):ℂ) * wave v (mix d s) = k := by
      unfold k
      rw [← square_pivot hp s]
      apply sum_subset (filter_subset _ _)
      exact fun d hd hd' => mul_eq_zero_of_right _ (hs _ fun h0 => hd' (mem_filter.mpr ⟨hd,h0⟩))
    have hne : P.Nonempty := by
      by_contra h0
      exact hk (h.symm.trans (by rw [not_nonempty_iff_eq_empty.mp h0,sum_empty]))
    change 2 ≤ P.card + _
    by_cases h1 : P.card = 1
    · obtain ⟨d,hd⟩ := card_eq_one.mp h1
      rw [hd,sum_singleton] at h
      have hm : d ∈ P := by simp [hd]
      have hd' := mem_filter.mp hm
      have hgood : mix d s ∈ G := by
        apply mem_filter.mpr
        refine ⟨hd'.2,?_⟩
        rcases sign_cases (mix d s) (thin x) with ha|ha
        · left; simpa [ha] using h
        · right; simpa [ha,neg_eq_iff_eq_neg] using h
      have pos : 0 < (hits (square x) G s).card :=
        card_pos.mpr ⟨d,mem_filter.mpr ⟨hd'.1,hgood⟩⟩
      omega
    · have := card_pos.mpr hne
      omega
  have hcount := sum_le_sum (s := univ) fun s _ => atLeast s
  rw [sum_add_distrib,hits_total,hits_total,← Nat.mul_add] at hcount
  have he : (∑ _ : H, 2 : ℕ) = 128 := by simp [H]
  rw [he] at hcount
  have hl := (by decide : ∀ a : L, (square a).card ≤ 4) x
  have := hcount.trans (Nat.mul_le_mul_right (S.card+G.card) hl)
  omega

end AegisOmega.Transfer
