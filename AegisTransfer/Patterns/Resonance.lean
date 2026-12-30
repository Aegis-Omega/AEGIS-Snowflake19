/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Calibrations

/-! An integer certificate for a physical obstruction at contrast 1/3.
The displayed rows include a left inverse scaled by 8. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 22000

namespace Resonance

def sampled (i : L) : H := ([0,18,27,23,30,2,11,37,44,53,60,32,41,49,56,5,12,38,47] : List H).getD i.val 0

def lost : Finset H := univ \ {0,2,5,11,12,16,18,23,27,30,32,37,38,41,44,47,49,53,56,60}

def back (x y : L) : ℤ :=
  ([[0,1,1,0,0,0,0,-1,-1,1,1,1,1,0,0,1,1,1,1],
    [0,-1,-1,1,1,0,0,0,0,-1,-1,0,0,1,1,0,0,0,0],
    [0,0,0,1,1,0,0,0,0,-1,-1,0,0,0,0,1,1,-1,-1],
    [0,0,0,0,0,-1,-1,0,0,0,0,1,1,0,0,1,1,-1,-1],
    [0,0,0,0,0,0,0,-1,-1,1,1,1,1,-1,-1,0,0,0,0],
    [2,1,-1,-1,1,-1,1,0,2,1,-1,-1,-1,-1,1,-1,-1,1,-1],
    [0,-1,1,0,0,1,-1,-1,1,1,-1,0,0,0,0,0,0,0,0],
    [2,0,0,0,0,0,0,2,0,0,0,-2,0,0,0,-2,0,0,0],
    [2,0,0,1,-1,-1,1,2,0,-1,1,-1,-1,0,0,-2,0,0,0],
    [-2,0,0,0,0,1,-1,-1,-1,1,-1,2,0,-1,1,1,1,-1,1],
    [2,0,0,0,0,0,0,0,2,0,0,-2,0,0,0,0,-2,0,0],
    [0,-1,1,0,0,1,-1,1,-1,-1,1,0,0,0,0,0,0,0,0],
    [-2,0,0,0,0,1,-1,-1,-1,-1,1,2,0,1,-1,1,1,-1,1],
    [2,0,0,-1,1,-1,1,0,2,1,-1,-1,-1,0,0,0,-2,0,0],
    [2,1,-1,1,-1,-1,1,2,0,-1,1,-1,-1,1,-1,-1,-1,1,-1],
    [0,1,1,-1,-1,-1,-1,-2,-2,1,1,1,1,-1,-1,1,1,1,1],
    [0,-1,-1,0,0,1,1,1,1,-1,-1,0,0,0,0,0,0,0,0],
    [0,1,1,-1,-1,0,0,-1,-1,0,0,1,1,0,0,0,0,0,0],
    [0,-1,-1,0,0,1,1,0,0,0,0,-1,-1,1,1,0,0,0,0]] : List (List ℤ)).getD x.val [] |>.getD y.val 0

def diff (x y : L) : ℤ :=
  ([[0,0,0,0,0,4,4,-2,-1,-1,2,-4,1,1,-4,0,0,0,0],
    [0,0,0,0,0,-8,1,0,1,-6,0,-1,6,-1,8,0,0,0,0],
    [0,0,0,0,0,-1,1,3,4,1,-3,-1,-1,-4,1,0,0,0,0],
    [0,0,0,0,0,0,0,3,3,0,-3,0,0,-3,0,0,0,0,0],
    [0,0,0,0,0,11,4,-5,-4,6,5,-4,-6,4,-11,0,0,0,0],
    [4,-8,-1,0,11,-10,-5,-3,-3,5,-7,5,5,-7,0,18,-4,7,-7],
    [4,1,1,0,4,-5,0,-5,-5,5,-5,0,5,-5,-5,9,-4,5,0],
    [-2,0,3,3,-5,-3,-5,4,4,-2,0,5,-2,0,7,-7,5,-5,0],
    [-1,1,4,3,-4,-3,-5,4,4,-2,0,5,-2,0,7,-8,4,-7,0],
    [-1,-6,1,0,6,5,5,-2,-2,0,2,-5,0,2,-5,6,1,0,-7],
    [2,0,-3,-3,5,-7,-5,0,0,2,-4,5,2,-4,3,7,-5,5,0],
    [-4,-1,-1,0,-4,5,0,5,5,-5,5,0,-5,5,5,-9,4,-5,0],
    [1,6,-1,0,-6,5,5,-2,-2,0,2,-5,0,2,-5,-6,-1,0,7],
    [1,-1,-4,-3,4,-7,-5,0,0,2,-4,5,2,-4,3,8,-4,7,0],
    [-4,8,1,0,-11,0,-5,7,7,-5,3,5,-5,3,10,-18,4,-7,7],
    [0,0,0,0,0,18,9,-7,-8,6,7,-9,-6,8,-18,0,0,0,0],
    [0,0,0,0,0,-4,-4,5,4,1,-5,4,-1,-4,4,0,0,0,0],
    [0,0,0,0,0,7,5,-5,-7,0,5,-5,0,7,-7,0,0,0,0],
    [0,0,0,0,0,-7,0,0,0,-7,0,0,7,0,7,0,0,0,0]] : List (List ℤ)).getD x.val [] |>.getD y.val 0

def signAt (s : H) (x : L) := wint s (thin x)

theorem sizes : lost.card = 44 ∧ (∀ i, sampled i ∉ lost) ∧
    diff 0 5 = 4 ∧ (∀ i j, diff i j = diff j i) ∧ (∑ i : L, diff i i) = 0 := by
  decide

theorem undo_int : ∀ i j : L,
    (∑ k : L, back i k * signAt (sampled k) j) = if i = j then 8 else 0 := by
  intro i
  fin_cases i <;> as_aux_lemma => decide

def plain (s t : H) : ℤ :=
  ∑ x, signAt s x * ∑ y, signAt t y * diff x y

/-- Intermediate columns G Wᵀ. The certificate has no authority until
`column_checked` verifies every entry, including the omitted zero columns. -/
def hint (t : H) (x : L) : ℤ :=
  match t.val with
  | 5 => ([-12,0,-12,-12,0,12,0,24,24,-12,0,0,-12,0,12,-12,0,0,0] : List ℤ).getD x.val 0
  | 12 => ([12,0,12,12,0,-12,0,0,0,12,-24,0,12,-24,-12,12,0,0,0] : List ℤ).getD x.val 0
  | 23 => ([0,8,8,0,0,-8,0,0,8,0,0,0,0,-8,8,-8,0,-8,0] : List ℤ).getD x.val 0
  | 30 => ([0,-8,-8,0,0,-8,0,0,8,0,0,0,0,-8,8,8,0,8,0] : List ℤ).getD x.val 0
  | 37 => ([-20,0,0,0,-20,0,-20,40,40,-20,0,20,-20,0,40,-40,20,-20,0] : List ℤ).getD x.val 0
  | 44 => ([20,0,0,0,20,-40,-20,0,0,20,-40,20,20,-40,0,40,-20,20,0] : List ℤ).getD x.val 0
  | 49 => ([0,28,0,0,-28,-28,0,0,0,-28,0,0,28,0,28,-28,0,0,28] : List ℤ).getD x.val 0
  | 53 => ([-4,4,4,0,-4,-4,-4,0,4,-4,0,4,4,-4,4,-4,4,0,0] : List ℤ).getD x.val 0
  | 56 => ([0,-28,0,0,28,-28,0,0,0,-28,0,0,28,0,28,28,0,0,-28] : List ℤ).getD x.val 0
  | 60 => ([4,-4,-4,0,4,-4,-4,0,4,-4,0,4,4,-4,4,4,-4,0,0] : List ℤ).getD x.val 0
  | _ => 0

theorem column_checked : ∀ t : H, t ∉ lost → ∀ x,
    (∑ y, signAt t y * diff x y) = hint t x := by
  intro t
  fin_cases t <;> as_aux_lemma => decide

theorem column_zero : ∀ t : H, t ∉ lost → ∀ s : H, s ∉ lost → s ≠ t →
    (∑ x, signAt s x * hint t x) = 0 := by
  intro t
  fin_cases t <;> as_aux_lemma => decide

theorem unshifted : ∀ s : H, s ∉ lost → ∀ t : H, t ∉ lost → s ≠ t → plain s t = 0 := by
  intro s hs t ht h
  unfold plain
  simp only [column_checked t ht]
  exact column_zero t ht s hs h

def diagonal81 (s : H) : ℤ :=
  ∑ x, ∑ y, signAt s x * signAt s y * 3^(4-gapBits thin x y) * diff x y

theorem shifted : ∀ s : H, s ∉ lost → diagonal81 s = 0 := by
  intro s
  fin_cases s <;> as_aux_lemma => decide

end Resonance
end AegisOmega.Transfer

