/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.EndToEnd

/-! The nonconstant frequencies are edges on seven vertices.
A derivative in direction i sees exactly its incident edges. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

namespace Stars
def active (n : L → ℤ) (i : V) := univ.filter fun x => crosses i x ∧ n x ≠ 0

theorem mem_active {n : L → ℤ} {i : V} {x : L} :
    x ∈ active n i ↔ crosses i x ∧ n x ≠ 0 := by simp [active]

def term (n : L → ℤ) (x : L) (s : H) := 2 * wint s (thin x) * n x

def diff (n : L → ℤ) (i : V) (s : H) := zband n s - zband n (flip i s)

theorem term_flip (n : L → ℤ) (x : L) (i : V) (s : H) :
    term n x (flip i s) = if crosses i x then -term n x s else term n x s := by
  unfold term flip
  rw [wint_mix]
  rcases wint_cases (bit i) (thin x) with h|h <;> simp [crosses,h]

theorem diff_sum (n : L → ℤ) (i : V) (s : H) :
    diff n i s = ∑ x ∈ active n i, term n x s := by
  unfold diff zband active
  rw [← sum_sub_distrib,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [flip,wint_mix]
  rcases wint_cases (bit i) (thin x) with h|h <;>
    by_cases hv : n x = 0 <;> simp [crosses,h,term,hv]; ring

theorem isolate {n : L → ℤ} {i : V} {x : L} (hx : x ∈ active n i) :
    ∃ j : V, i ≠ j ∧ (∀ k : V, crosses k x ↔ k = i ∨ k = j) ∧
      ∀ y ∈ active n i, crosses j y ↔ x = y := by
  obtain ⟨j,hij,hx',hh⟩ := star_data i x (mem_active.mp hx).1
  refine ⟨j,hij,hh,fun y hy => ⟨fun he => ?_,?_⟩⟩
  · obtain ⟨k,_,hk,hc⟩ := star_data i y (mem_active.mp hy).1
    have eq := ((hc j).mp he).resolve_left (Ne.symm hij)
    exact hx'.symm.trans (by rwa [eq])
  · rintro rfl
    exact (hh j).mpr (Or.inr rfl)

theorem single_flip {n : L → ℤ} {i : V} {x : L} (hx : x ∈ active n i)
    {j : V} (hj : ∀ y ∈ active n i, crosses j y ↔ x = y) (s : H) :
    diff n i (flip j s) = diff n i s - 2 * term n x s := by
  rw [diff_sum,diff_sum,← add_sum_erase _ _ hx,← add_sum_erase _ (fun y => term n y s) hx]
  have he : ∑ y ∈ (active n i).erase x, term n y (flip j s) =
      ∑ y ∈ (active n i).erase x, term n y s := by
    refine sum_congr rfl fun y hy => ?_
    rw [term_flip,ite_eq_right (fun h => (mem_erase.mp hy).1 ((hj _ (mem_erase.mp hy).2).mp h).symm)]
  rw [he,term_flip,ite_eq_left ((hj x hx).mpr rfl)]
  ring

end Stars
end AegisOmega.Transfer
