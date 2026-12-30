/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Words

/-! A surviving singleton determines a unique direction of the full code.
This will handle the second evolution, whose off-diagonal entries are damped
without translation and whose diagonal is mixed by the first evolution. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 1300000

theorem min_word {z : H → ℂ} (hw : Word z) {S : Finset H} (hc : S.card ≤ 16)
    (hs : ∀ i ∉ S, z i = 0) (hn : ∃ i, z i ≠ 0) :
    S.card = 16 ∧ ∃ x : L, ∃ k : ℂ, k ≠ 0 ∧
      ∀ t ∈ S, z t = W t (thin x) * k := by
  classical
  obtain ⟨i,hi⟩ := hn
  have eqc : S.card = 16 := by
    by_contra h
    exact hi (word_zero hw (show S.card ≤ 15 by omega) hs i)
  refine ⟨eqc,?_⟩
  obtain ⟨v,rfl⟩ := hw
  let T := univ.filter (fun y => v y ≠ 0)
  have ht : T.Nonempty := by
    by_contra hu
    apply hi
    exact sum_eq_zero fun y _ => mul_eq_zero_of_right _ (by
      by_contra hy
      exact hu ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩)
  obtain ⟨x,hx,hmin⟩ := exists_min_image T fee ht
  have hp (y : L) (hy : y ∈ (above x).erase x) : v y = 0 := by
    by_contra h
    exact (neighbours_lt hy).not_ge (hmin y (mem_filter.mpr ⟨mem_univ y,h⟩))
  let k : ℂ := (square x).card * v x
  have hk : k ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (square_card x).ne')
    (mem_filter.mp hx).2
  refine ⟨x,k,hk,fun t ht' => ?_⟩
  have he : (S.erase t).card ≤ 15 := by rw [card_erase_of_mem ht',eqc]
  obtain ⟨s,hs0,hs1,hs2,hs3⟩ := survivor (S.erase t) he (fstBit x) (sndBit x)
  have off (d : H) (hd : d ∈ square x) (hd' : mix d s ≠ t) : wave v (mix d s) = 0 := by
    apply hs
    intro h
    have h' := mem_erase.mpr ⟨hd',h⟩
    simp only [square,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact hs0 (by simpa using h')
    · exact hs1 h'
    · exact hs2 h'
    · exact hs3 h'
  have hsum := square_pivot hp s
  have hd : ∃ d ∈ square x, mix d s = t := by
    by_contra! hn
    apply hk
    rw [show k = _ from hsum.symm]
    exact sum_eq_zero fun d h => mul_eq_zero_of_right _ (off d h (hn d h))
  obtain ⟨d,hd,hdt⟩ := hd
  rw [sum_eq_single_of_mem d hd,hdt] at hsum
  · change (W t (thin x) : ℂ) * wave v t = k at hsum
    rcases sign_cases t (thin x) with ht|ht
    · simpa [ht] using hsum
    · simpa [ht, neg_eq_iff_eq_neg] using hsum
  · intro d' hd' hne
    apply mul_eq_zero_of_right
    apply off _ hd'
    intro hh
    rw [← hdt,mix_comm _ s,mix_comm d s] at hh
    exact hne ((translate s).injective hh)

def lone (M : Finset H) (s : H) (z : H → ℂ) :=
  s ∉ M ∧ z s ≠ 0 ∧ Word z ∧ ∀ r ∉ M, r ≠ s → z r = 0

theorem lone_signs {M : Finset H} (hm : M.card ≤ 15) {s : H} {z : H → ℂ} (h : lone M s z) :
    M.card = 15 ∧ ∀ f ∈ M, z f = z s ∨ z f = -z s := by
  obtain ⟨hs,hne,hw,hz⟩ := h
  have hc : (insert s M).card ≤ 16 := by rw [card_insert_of_notMem hs]; omega
  obtain ⟨eq,x,k,_,he⟩ := min_word hw hc
    (fun i h => hz i (fun h' => h (mem_insert_of_mem h')) (fun h' => h (mem_insert.mpr (.inl h'))))
    ⟨s,hne⟩
  rw [card_insert_of_notMem hs] at eq
  refine ⟨by omega,fun f hf => ?_⟩
  rw [he f (mem_insert_of_mem hf),he s (mem_insert_self _ _)]
  rcases sign_cases f (thin x) with ha|ha <;> rcases sign_cases s (thin x) with hb|hb <;>
    simp [ha,hb]

end AegisOmega.Transfer
