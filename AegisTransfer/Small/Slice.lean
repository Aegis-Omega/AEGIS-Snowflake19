/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Axis

/-! A nonzero restriction to a sign half with two spin indices occupies eight or more sensors. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

abbrev Dir := Fin 21

/-- The 21 unordered pairs of spins, given by their six-bit labels. -/
def axis (p : Dir) : H :=
  ([1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32,33,34,36,40,48] : List H).getD p.val 0

theorem axis_facts : Function.Injective axis ∧ ∀ p, axis p ≠ 0 := by
  constructor
  · unfold Function.Injective
    decide
  · decide

theorem axis_of_edge : ∀ i : V, ∀ x y : L, x ≠ y → crosses i x → crosses i y →
    ∃ p, axis p = mix (thin x) (thin y) := by decide

def order (p : Dir) (u : H) :=
    u.val + if u.val &&& (axis p).val = 0 then 0 else 128

theorem backstep : ∀ (p : Dir) (u : H), u ≠ 0 → wint u (axis p) = 1 →
    ∃ i : V, wint (bit i) (axis p) = 1 ∧ order p (Stars.flip i u) < order p u := by
  decide

theorem half32 : ∀ (p : Dir), (univ.filter fun u => wint u (axis p) = 1).card = 32 := by
  decide

theorem along {p : Dir} {f : H → ℤ}
    (hi : ∀ i : V, wint (bit i) (axis p) = 1 → ∀ s, live (f (Stars.flip i s)) = live (f s))
    (s u : H) (hu : wint u (axis p) = 1) : live (f (mix u s)) = live (f s) := by
  induction u using WellFounded.induction (measure (order p)).wf with
  | h u ih =>
    by_cases hh : u = 0
    · rw [hh,mix_comm,mix_zero]
    obtain ⟨i,ha,hb⟩ := backstep p u hh hu
    have he : wint (Stars.flip i u) (axis p) = 1 := by rw [Stars.flip,wint_mix,hu,ha,one_mul]
    have hw := ih _ hb he
    rw [Stars.flip,mix_assoc] at hw
    exact (hi i ha (mix u s)).symm.trans hw

theorem rigid {p : Dir} {f : H → ℤ} (hc : count f < 32)
    (hi : ∀ i : V, wint (bit i) (axis p) = 1 → ∀ s, live (f (Stars.flip i s)) = live (f s))
    (s : H) : f s = 0 := by
  by_contra h
  let T := univ.filter fun u => wint u (axis p) = 1
  have hs : T.image (fun u => mix u s) ⊆ marked f := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    have he := along hi s u (mem_filter.mp hu).2
    apply mem_marked.mpr
    intro hx
    simp [hx,h,live] at he
  have hin : Function.Injective (fun u => mix u s) := by
    intro a b he
    simpa only [mix_comm _ s,mix_cancel] using congrArg (mix s) (show mix a s = mix b s from he)
  have hl := card_le_card hs
  rw [card_image_of_injective _ hin,show T.card = 32 from half32 p] at hl
  rw [count_support] at hc
  exact (Nat.not_le_of_lt hc) hl

def jump (i : V) (f : H → ℤ) (s : H) := f s - f (Stars.flip i s)

theorem jump_bound (i : V) (f : H → ℤ) : count (jump i f) ≤ 2 * count f := by
  have hh := sum_le_sum (s:=univ) fun s _ => live_diff (f s) (f (Stars.flip i s))
  rw [sum_add_distrib,sum_flip i (fun t => live (f t))] at hh
  simpa [jump,count,two_mul] using hh

def gateHalf (p : Dir) (b : ℤ) (f : H → ℤ) (s : H) :=
  if wint s (axis p) = b then f s else 0

theorem jump_half (p : Dir) (b : ℤ) (f : H → ℤ) (i : V)
    (hi : wint (bit i) (axis p) = 1) :
    jump i (gateHalf p b f) = gateHalf p b (jump i f) := by
  funext s
  simp only [jump,gateHalf,Stars.flip,wint_mix,hi,one_mul]
  split <;> simp

theorem live_neg (a : ℤ) : live (-a) = live a := by simp [live]

end AegisOmega.Transfer.Small
