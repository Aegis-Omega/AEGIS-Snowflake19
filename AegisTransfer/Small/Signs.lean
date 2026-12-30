/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Synthesis

/-! If a linear combination of five signs vanishes on more than one quarter of the cube, its nonzero coefficients agree up to sign. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

def turn (i : Slot) (s : Face) : Face := ⟨(s.val ^^^ (2 ^ i.val)) % 32, Nat.mod_lt _ (by decide)⟩

theorem turn_facts : ∀ (i : Slot) (s : Face),
    turn i (turn i s) = s ∧
    ∀ j, signAt (turn i s) j = if i = j then -signAt s j else signAt s j := by decide

theorem turn_sum (i : Slot) (f : Face → ℕ) :
    ∑ t, f (turn i t) = ∑ t, f t := by
  let g : Equiv.Perm Face := ⟨turn i,turn i,fun s => (turn_facts i s).1,fun s => (turn_facts i s).1⟩
  exact Equiv.sum_comp g f

theorem turned (a : Slot → ℤ) (i : Slot) (s : Face) :
    form a (turn i s) = form a s - 2 * (signAt s i * a i) := by
  have hr : ∑ j ∈ univ.erase i, signAt (turn i s) j * a j =
      ∑ j ∈ univ.erase i, signAt s j * a j := by
    refine sum_congr rfl fun j hj => ?_
    rw [(turn_facts i s).2,ite_eq_right (Ne.symm (mem_erase.mp hj).1)]
  rw [form,form,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => signAt s j * a j) (mem_univ i),
    hr,(turn_facts i s).2,ite_eq_left rfl]
  ring

theorem sign_cases : ∀ s i, signAt s i = 1 ∨ signAt s i = -1 := by decide

theorem four_lower (x y z : ℤ) (hy : y ≠ 0) (hz : z ≠ 0)
    (h₁ : y ≠ z) (h₂ : y ≠ -z) :
    3 ≤ live x + live (x-2*y) + (live (x-2*z) + live (x-2*z-2*y)) := by
  unfold live
  split_ifs <;> omega

theorem magnitude {a : Slot → ℤ} (h : (faceSupport a).card < 24)
    {i j : Slot} (hi : a i ≠ 0) (hj : a j ≠ 0) : a i = a j ∨ a i = -a j := by
  by_contra! hn
  have hij : j ≠ i := fun he => hn.1 (congrArg a he.symm)
  let F (s : Face) := live (form a s)
  let G (s : Face) := F s + F (turn i s)
  have hl (t : Face) : 3 ≤ G t + G (turn j t) := by
    dsimp only [F,G]
    rw [turned a i t,turned a i (turn j t),turned a j t,(turn_facts j t).2,ite_eq_right hij]
    apply four_lower
    all_goals rcases sign_cases t i with h1|h1 <;> rcases sign_cases t j with h2|h2 <;>
      simp only [h1,h2,one_mul,neg_mul] <;> omega
  have ht := sum_le_sum (s:=univ) fun t _ => hl t
  have he : ∑ t, F t = (faceSupport a).card := by
    rw [faceSupport,card_filter]
    simp only [F,live,ne_eq,ite_not]
  have hu : (∑ _ : Face, 3 : ℕ) = 96 := by simp [Face]
  rw [hu,sum_add_distrib,turn_sum j G] at ht
  have hg : ∑ s, G s = (faceSupport a).card + (faceSupport a).card := by
    unfold G
    rw [sum_add_distrib,turn_sum,he]
  rw [hg] at ht
  omega

abbrev Vec5 := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3

def signed (x : Fin 3) : ℤ := (x.val : ℤ) - 1

def entries5 (q : Vec5) (i : Slot) : ℤ :=
  signed (![q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2] i)

theorem signs_normal {a : Slot → ℤ} (h : (faceSupport a).card < 24)
    (hne : 0 < (faceSupport a).card) :
    ∃ (q : Vec5) (z : ℤ), z ≠ 0 ∧ ∀ i, a i = z * entries5 q i := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! ht
    simp [faceSupport,form,ht] at hne
  have hz (j : Slot) : ∃ v : Fin 3, a j = a i * signed v := by
    by_cases hj : a j = 0
    · exact ⟨1,by rw [hj,show signed 1 = 0 by decide,mul_zero]⟩
    rcases magnitude h hj hi with he|he
    · exact ⟨2,by rw [he,show signed 2 = 1 by decide,mul_one]⟩
    · exact ⟨0,by rw [he,show signed 0 = -1 by decide,mul_neg_one]⟩
  choose f hf using hz
  refine ⟨(f 0,f 1,f 2,f 3,f 4),a i,hi,fun j => ?_⟩
  fin_cases j <;> exact hf _

theorem support_scale {a : Slot → ℤ} {q : Vec5} {z : ℤ} (hz : z ≠ 0)
    (he : ∀ i, a i = z * entries5 q i) : faceSupport a = faceSupport (entries5 q) := by
  ext t
  have ht : form a t = z * form (entries5 q) t := by
    simp only [form,he,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [faceSupport,faceSupport,mem_filter,mem_filter,ht]
  simp [hz]

end AegisOmega.Transfer.Small
