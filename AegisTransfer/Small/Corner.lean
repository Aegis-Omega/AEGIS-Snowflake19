/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Patterns.Spectrum

/-! A four-point inequality for two directions with no common active edge. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

theorem coefficient (n : L → ℤ) (x : L) :
    ∑ s, wint s (thin x) * zband n s = 64 * n x := by
  have e := inverse_general thin_injective (fun y => (n y:ℝ)) x
  simp only [← wint_real,← zband_cast] at e
  exact_mod_cast e

theorem no_common {n : L → ℤ} {i j : V} (hd : Disjoint (Stars.active n i) (Stars.active n j))
    (s : H) : diff n i (Stars.flip j s) = diff n i s := by
  rw [diff_sum,diff_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [term_flip,ite_eq_right]
  intro h
  exact (disjoint_left.mp hd hx (Stars.mem_active.mpr ⟨h,(Stars.mem_active.mp hx).2⟩)).elim

/-- Four sensor values on a square with vanishing mixed difference. -/
theorem four_cost (a b c d : ℤ) (h : c - d = a - b) :
    live (a-b) + live (a-c) + live (a+d) ≤ live a + live b + (live c + live d) := by
  unfold live
  split_ifs <;> omega

def retained (n : L → ℤ) (i j : V) (x : L) :=
  n x + wint (bit i) (thin x) * (wint (bit j) (thin x) * n x)

theorem forward (n : L → ℤ) (i j : V) (s : H) :
    zband (retained n i j) s = zband n s + zband n (Stars.flip i (Stars.flip j s)) := by
  unfold zband
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [retained,Stars.flip,wint_mix]
  ring

theorem square_bound {n : L → ℤ} {i j : V} (hd : Disjoint (Stars.active n i) (Stars.active n j)) :
    count (diff n i) + count (diff n j) + count (zband (retained n i j)) ≤
      4 * count (zband n) := by
  have he (s : H) :
      live (diff n i s) + live (diff n j s) + live (zband (retained n i j) s) ≤
      live (zband n s) + live (zband n (Stars.flip i s)) +
        (live (zband n (Stars.flip j s)) + live (zband n (Stars.flip i (Stars.flip j s)))) := by
    rw [forward]
    exact four_cost _ _ _ _ (no_common hd s)
  have h := sum_le_sum (s:=univ) fun s _ => he s
  simp only [sum_add_distrib] at h
  rw [sum_flip j (fun u => live (zband n (Stars.flip i u))),
    sum_flip i (fun u => live (zband n u)),sum_flip j (fun u => live (zband n u))] at h
  unfold count
  omega

theorem large {n : L → ℤ} {i : V} (h : 3 ≤ (Stars.active n i).card) :
    40 ≤ count (diff n i) := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp h
  exact three_terms hx hy hz hxy hxz hyz

/-- Two disjoint large stars force every active coefficient onto those stars. -/
theorem covered {n : L → ℤ} (h : count (zband n) ≤ 23) {i j : V}
    (hi : 3 ≤ (Stars.active n i).card) (hj : 3 ≤ (Stars.active n j).card)
    (hd : Disjoint (Stars.active n i) (Stars.active n j)) {x : L} (hx : n x ≠ 0) :
    crosses i x ∨ crosses j x := by
  have hs := square_bound hd
  have ha := large hi
  have hb := large hj
  let r := retained n i j
  have hc : (marked (zband r)).card ≤ 15 := by
    change (univ.filter fun s => zband r s ≠ 0).card ≤ 15
    rw [← count_support]
    unfold r
    omega
  have hz (s : H) : zband r s = 0 := by
    have hs0 := small_separates hc _ (int_word r) (fun t ht => by
      have hh : zband r t = 0 := not_ne_iff.mp fun hn => ht (mem_marked.mpr hn)
      rw [hh,Int.cast_zero]) s
    exact_mod_cast hs0
  have e := coefficient r x
  simp only [hz,mul_zero,sum_const_zero] at e
  by_contra! ho
  obtain ⟨hi',hj'⟩ := ho
  have ei := (wint_cases (bit i) (thin x)).resolve_right (fun hh => hi' (by simpa [crosses] using hh))
  have ej := (wint_cases (bit j) (thin x)).resolve_right (fun hh => hj' (by simpa [crosses] using hh))
  simp only [r,retained,ei,ej,one_mul] at e
  omega

end AegisOmega.Transfer.Small
