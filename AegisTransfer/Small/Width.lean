/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Pencil

/-! A simultaneous support bound for every number of independently addressable coordinates. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


/-- Normalization is unnecessary. Each row only needs to be nonzero at its own
distinguished coordinate and zero at the other distinguished coordinates. -/
def freeOn (P S : Finset H) :=
  ∀ p ∈ P, ∃ f, Word f ∧ (∀ s ∉ S, f s = 0) ∧ f p ≠ 0 ∧ ∀ q ∈ P, q ≠ p → f q = 0

theorem simultaneous_size (P S : Finset H) (hp : freeOn P S) :
    2^P.card * (32 - S.card) ≤ 32 := by
  induction P using Finset.induction_on generalizing S with
  | empty => simp
  | @insert p P hn ih =>
    by_cases h : S.card < 32
    · obtain ⟨_,⟨v,rfl⟩,hs,hv,hz⟩ := hp p (mem_insert_self _ _)
      obtain ⟨x,hx,hvx⟩ := edge_nonconstant (S:=S) (by omega) hs hv
      have other (i : P) : ∃ w : L → ℂ, onSet S w ∧ wave w i.val ≠ 0 ∧
          ∀ j ∈ P, j ≠ i.val → wave w j = 0 := by
        obtain ⟨_,⟨w,rfl⟩,h1,h2,h3⟩ := hp _ (mem_insert_of_mem i.property)
        exact ⟨w,h1,h2,fun j hj => h3 j (mem_insert_of_mem hj)⟩
      choose w hw hw' hw'' using other
      let u (i : P) := cancelAt x v (w i)
      have hi : freeOn P (sites u) := by
        intro i hi
        let k : P := ⟨i,hi⟩
        have he (j : H) (hj : j ∈ P) : wave (u k) j = v x * wave (w k) j := by
          have hjp : j ≠ p := fun e => hn (e ▸ hj)
          rw [show u k = cancelAt x v (w k) by rfl,cancel_eval,
            hz j (mem_insert_of_mem hj) hjp,mul_zero,sub_zero]
        exact ⟨_,⟨u k,rfl⟩,fun s h' => not_ne_iff.mp fun e => h' (mem_sites.mpr ⟨k,e⟩),
          by rw [he _ hi];exact mul_ne_zero hvx (hw' k),
          fun j hj hji => by rw [he j hj, hw'' k j hj hji,mul_zero]⟩
      have hd := residual (w:=u) hs (fun i => cancel_on hs (hw i) x) hx hvx
        (fun _ => by dsimp [u,cancelAt];ring)
      rw [card_insert_of_notMem hn,pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (by omega : 2 * (32 - S.card) ≤
        32 - (sites u).card)).trans (ih _ hi)
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt h),mul_zero]
      decide

theorem pivot_size {M : Finset H} (hc : M.card ≤ 25)
    {P : Finset H} (h : ∀ i ∈ P, ∃ f, lone M i f) : P.card ≤ 3 := by
  by_contra! he
  obtain ⟨Q,hQ,hcQ⟩ := exists_subset_card_eq (show 4 ≤ P.card by omega)
  have hi : freeOn Q (M ∪ Q) := by
    intro i hi
    obtain ⟨f,hf⟩ := h i (hQ hi)
    refine ⟨f,hf.2.2.1,?_,hf.2.1,?_⟩
    · intro s hs
      exact hf.2.2.2 _ (fun e => hs (mem_union_left _ e))
        (fun e => hs (mem_union_right _ (e ▸ hi)))
    · intro j hj
      obtain ⟨_,hg⟩ := h j (hQ hj)
      exact hf.2.2.2 _ hg.1
  have hl := simultaneous_size _ _ hi
  have hle := card_union_le M Q
  rw [hcQ] at hl
  omega

end AegisOmega.Transfer.Small
