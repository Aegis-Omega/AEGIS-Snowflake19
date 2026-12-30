/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Signs

/-! Finite verification on the five signs. Opposite sign vectors are counted once as identical supports. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

def candidates (w : Bool) :=
  (univ : Finset Vec5).filter fun q =>
    (w = true ∨ entries5 q 4 = 0) ∧ (faceSupport (entries5 q)).card = 20

def shapes (w : Bool) := (candidates w).image fun q => faceSupport (entries5 q)

set_option maxHeartbeats 12000000 in
theorem table_gap : ∀ q : Vec5, let n := (faceSupport (entries5 q)).card
    19 < n → n < 24 → n = 20 := by
  decide

set_option maxHeartbeats 12000000 in
theorem table_size (w : Bool) : (shapes w).card = if w then 40 else 8 := by
  cases w <;> decide

theorem shapes_iff (p : Dir) (U : Finset Face) :
    U ∈ shapes (wide p) ↔
    19 < U.card ∧ U.card < 24 ∧ ∃ a, lawful p a ∧ U = faceSupport a := by
  rw [shapes,mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨h,hk⟩ := (mem_filter.mp hq).2
    refine ⟨by omega,by omega,entries5 q,fun i hi => ?_,rfl⟩
    simp only [valid,Bool.or_eq_false_iff,decide_eq_false_iff_not] at hi
    rcases h with hh|hh
    · simp [hh] at hi
    · have hb : ∀ z : Slot, 4 ≤ z.val → z = 4 := by decide
      have hle : 4 ≤ i.val := (not_lt.mp hi.2)
      rwa [hb i hle]
  · rintro ⟨hh,hc,a,ha,rfl⟩
    obtain ⟨q,z,hz,he⟩ := signs_normal hc (by omega)
    have hf := support_scale hz he
    rw [hf] at hc hh
    refine ⟨q,mem_filter.mpr ⟨mem_univ _,?_,table_gap q hh hc⟩,hf.symm⟩
    by_cases hp : wide p
    · exact Or.inl hp
    · have hh4 := ha 4 (by simp [valid,hp])
      rw [he] at hh4
      exact Or.inr ((mul_eq_zero.mp hh4).resolve_left hz)

end AegisOmega.Transfer.Small
