/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Threshold

/-! Removing an active edge from a family of words costs half of the excess over a full cube. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


/- Support unions of a family, and of its directional derivatives. -/
open scoped Classical in
def sites {I : Type} (w : I → L → ℂ) :=
  univ.filter fun s : H => ∃ a, wave (w a) s ≠ 0

open scoped Classical in
def changes {I : Type} (w : I → L → ℂ) (i : V) :=
  univ.filter fun s : H => ∃ a, Stars.jump (w a) i s ≠ 0

variable {I : Type} {w : I → L → ℂ}

theorem mem_sites {s : H} : s ∈ sites w ↔ ∃ a, wave (w a) s ≠ 0 := by simp [sites]

theorem mem_changes {s : H} {i : V} :
    s ∈ changes w i ↔ ∃ a, Stars.jump (w a) i s ≠ 0 := by simp [changes]

def both (i : V) (C : Finset H) := C.filter fun s => Stars.flip i s ∈ C

theorem double_cost (w : I → L → ℂ) (i : V) :
    2 * (sites w).card ≤ (changes w i).card + 2 * (both i (sites w)).card := by
  let mark : Finset H → H → ℕ := fun C s => if s ∈ C then 1 else 0
  have add (s : H) : mark (sites w) s + mark (sites w) (Stars.flip i s) ≤
      mark (changes w i) s + 2 * mark (both i (sites w)) s := by
    by_cases h : s ∈ changes w i
    · by_cases ha : s ∈ sites w <;> by_cases hb : Stars.flip i s ∈ sites w <;>
        simp [mark,both,h,ha,hb]
    · have same : s ∈ sites w ↔ Stars.flip i s ∈ sites w := by
        have eq (a : I) : wave (w a) s = wave (w a) (Stars.flip i s) :=
          sub_eq_zero.mp (not_ne_iff.mp fun e => h (mem_changes.mpr ⟨a,e⟩))
        simp only [mem_sites,eq]
      by_cases h' : Stars.flip i s ∈ sites w <;> simp [mark,both,h,same,h']
  have tot (C : Finset H) : ∑ s, mark C s = C.card := by
    dsimp only [mark]
    rw [← sum_filter]
    simp
  have h := sum_le_sum (s:=univ) fun s _ => add s
  rwa [sum_add_distrib,sum_add_distrib,sum_flip i (mark (sites w)),← mul_sum,tot,tot,tot,← two_mul] at h

/-- If the distinguished word uses an edge absent in every other word,
the union for the other words has size at most 2|S| - 32. -/
theorem residual {S : Finset H} {v : L → ℂ} {x : L}
    (hv : ∀ s ∉ S, wave v s = 0) (hw : ∀ a s, s ∉ S → wave (w a) s = 0)
    (hx : x ≠ 0) (hvx : v x ≠ 0) (hwx : ∀ a, w a x = 0) :
    64 + 2 * (sites w).card ≤ 4 * S.card := by
  obtain ⟨i,hi⟩ := every_edge x hx
  obtain ⟨j,hj,hj'⟩ := dispersed hi hvx
  let J := loc (Stars.jump v i) ∪ changes w i
  have h1 := pairing j (S:=J) (A:=univ) (B:=changes w i) (fun s _ => by
    by_cases hs : Stars.jump v i s = 0
    · exact Or.inr (mem_union_left _ (mem_loc.mpr fun he => hj s (hs.trans he.symm)))
    · exact Or.inl (mem_union_left _ (mem_loc.mpr hs))) (fun s hs => by
      refine ⟨mem_union_right _ hs,mem_union_right _ (mem_changes.mpr ?_)⟩
      obtain ⟨a,ha⟩ := mem_changes.mp hs
      exact ⟨a,by rwa [← hj' (w a) (hwx a) s]⟩)
  have inc : sites w ⊆ S := by
    intro s hs
    obtain ⟨a,ha⟩ := mem_sites.mp hs
    exact Classical.byContradiction fun e => ha (hw a s e)
  have h2 := pairing i (S:=S) (A:=J) (B:=both i (sites w))
    (fun s hs => by
      rcases mem_union.mp hs with hm|hm
      · exact jump_pair hv i s hm
      · obtain ⟨a,ha⟩ := mem_changes.mp hm
        exact jump_pair (hw a) i s (mem_loc.mpr ha))
    (fun s hs => ⟨inc (mem_filter.mp hs).1,inc (mem_filter.mp hs).2⟩)
  have h3 := double_cost w i
  have h64 : (univ : Finset H).card = 64 := by simp [H]
  omega

end AegisOmega.Transfer.Small
