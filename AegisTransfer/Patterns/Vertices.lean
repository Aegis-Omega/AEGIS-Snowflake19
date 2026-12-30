/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Sparse

/-! The nonconstant frequencies are edges on seven vertices.
A derivative in direction i sees exactly its incident edges. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

namespace Stars
abbrev V := Fin 7
def bit (i : V) : H := ([1,2,4,8,16,32,63] : List H).getD i.val 0

def flip (i : V) (s : H) := mix (bit i) s

def edge (i j : V) : L :=
  ([[0,8,9,0,6,7,5],[8,0,1,13,0,15,3],[9,1,0,12,4,0,17],
    [0,13,12,0,11,10,14],[6,0,4,11,0,18,16],[7,15,0,10,18,0,2],
    [5,3,17,14,16,2,0]] : List (List L)).getD i.val [] |>.getD j.val 0

def crosses (i : V) (x : L) : Bool := decide (wint (bit i) (thin x) = -1)

theorem star_data : ∀ (i : V) (x : L), crosses i x →
    ∃ j : V, i ≠ j ∧ edge i j = x ∧ ∀ k : V, crosses k x ↔ k = i ∨ k = j := by
  decide

theorem every_edge : ∀ x : L, x ≠ 0 → ∃ i, crosses i x := by decide

theorem two_others : ∀ i j k : V, ∃ r t : V,
    r ≠ i ∧ r ≠ j ∧ r ≠ k ∧ t ≠ i ∧ t ≠ j ∧ t ≠ k ∧ r ≠ t := by decide

theorem disjoint_data : ∀ i j k : V, j ≠ k →
    bit j ≠ bit k ∧ bit j ≠ mix (bit i) (bit k) ∧ bit i ≠ 0 := by decide

theorem bit_ne (i : V) : bit i ≠ 0 := (disjoint_data i 0 1 (by decide)).2.2

theorem disjoint (i j k : V) (h : j ≠ k) (s : H) :
    flip j s ≠ flip k s ∧ flip j s ≠ flip i (flip k s) := by
  have hi := disjoint_data i j k h
  simpa only [flip,← mix_assoc, mix_comm _ s] using
    (show mix (bit j) s ≠ mix (bit k) s ∧ mix (bit j) s ≠ mix (mix (bit i) (bit k)) s from
    ⟨fun e => hi.1 ((translate s).injective (by simpa only [translate,Equiv.coe_fn_mk,mix_comm s] using e)),
      fun e => hi.2.1 ((translate s).injective (by simpa only [translate,Equiv.coe_fn_mk,mix_comm s] using e))⟩)

@[simp] theorem twice (i : V) (s : H) : flip i (flip i s) = s := mix_cancel _ _

theorem flip_ne (i : V) (s : H) : flip i s ≠ s := by
  intro e
  have h : mix s (bit i) = mix s 0 := by rw [mix_zero,mix_comm]; exact e
  exact bit_ne i ((translate s).injective h)

theorem sum_flip (i : V) (f : H → ℕ) : ∑ s, f (flip i s) = ∑ s, f s :=
  Equiv.sum_comp (translate (bit i)) f

end Stars
end AegisOmega.Transfer
