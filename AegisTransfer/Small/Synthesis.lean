/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Coordinates

/-! Analysis and synthesis of all words confined to a sign half. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

def form (a : Slot → ℤ) (t : Face) := ∑ i, signAt t i * a i
def faceSupport (a : Slot → ℤ) := univ.filter fun t => form a t ≠ 0
def lawful (p : Dir) (a : Slot → ℤ) := ∀ i, valid p i = false → a i = 0

def synth (p : Dir) (b : Bool) (a : Slot → ℤ) (x : L) :=
  ∑ i, ((if lhs p i = x then a i else 0) + (if rhs p i = x then tone b * a i else 0))

def takeCoeffs (p : Dir) (n : L → ℤ) (i : Slot) :=
  if valid p i then n (lhs p i) else 0

theorem take_lawful (p : Dir) (n : L → ℤ) : lawful p (takeCoeffs p n) := by
  intro i h
  simp [takeCoeffs,h]

theorem at_sign (n : L → ℤ) (u : H) (h : ∀ x : L, thin x ≠ u) :
    ∑ s, wint s u * zband n s = 0 := by
  simp only [zband,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  simp_rw [← mul_assoc,← wint_right,← sum_mul]
  change score univ (mix u (thin x)) * n x = _
  have he : mix u (thin x) ≠ 0 := fun h0 => h x ((mix_eq_zero _ _).mp h0).symm
  rw [score_all,ite_eq_right he,zero_mul]

theorem masked_coeff {n : L → ℤ} {p : Dir} {b : Bool}
    (hf : ∀ s, wint s (axis p) ≠ tone b → zband n s = 0) (x : L) :
    ∑ s, wint s (mix (thin x) (axis p)) * zband n s = 64 * (tone b * n x) := by
  rw [mul_left_comm,← coefficient n x,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [wint_right]
  by_cases he : wint s (axis p) = tone b
  · rw [he]
    ring
  · rw [hf s he,mul_zero,mul_zero,mul_zero]

theorem paired {n : L → ℤ} {p : Dir} {b : Bool}
    (hf : ∀ s, wint s (axis p) ≠ tone b → zband n s = 0)
    (x y : L) (he : mix (thin x) (thin y) = axis p) : n y = tone b * n x := by
  have h := masked_coeff hf x
  rw [← he,mix_cancel,coefficient] at h
  omega

theorem synth_take {n : L → ℤ} {p : Dir} {b : Bool}
    (hf : ∀ s, wint s (axis p) ≠ tone b → zband n s = 0) :
    synth p b (takeCoeffs p n) = n := by
  funext x
  by_cases hp : ∃ y : L, mix (thin x) (thin y) = axis p
  · obtain ⟨y,hy⟩ := hp
    obtain ⟨i,hi,hix⟩ := coordinate_covers p x y hy
    have ha := paired hf _ _ (coordinate_data p i hi).1
    rw [synth,sum_eq_single i]
    · have hne := (coordinate_disjoint p i i hi hi).2.2
      rcases hix with rfl | rfl
      · simp [takeCoeffs,hi,Ne.symm hne]
      · simp [takeCoeffs,hi,hne,ha]
    · intro j _ hji
      by_cases hj : valid p j
      · have h1 := coordinate_disjoint p j i hj hi
        have h2 := coordinate_disjoint p i j hi hj
        rcases hix with rfl|rfl
        · simp [mt h1.1 hji,Ne.symm h2.2.2]
        · simp [h1.2.2,mt h1.2.1 hji]
      · simp [takeCoeffs,hj]
    · simp
  · have hn : ∀ y, thin y ≠ mix (thin x) (axis p) := by
      intro y he
      exact hp ⟨y,by rw [he,mix_cancel]⟩
    have h0 := masked_coeff hf x
    rw [at_sign _ _ hn] at h0
    have hx : n x = 0 := by cases b <;> simp [tone] at h0 <;> omega
    rw [hx,synth]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : valid p i
    · have h1 := (coordinate_data p i hi).1
      have h2 : lhs p i ≠ x := by rintro rfl;exact hp ⟨_,h1⟩
      have h3 : rhs p i ≠ x := by rintro rfl;exact hp ⟨_,(mix_comm _ _).trans h1⟩
      simp [h2,h3]
    · simp [takeCoeffs,hi]

theorem synth_value {p : Dir} {a : Slot → ℤ} (ha : lawful p a)
    (b e : Bool) (t : Face) :
    zband (synth p b a) (dec p e t) =
      (1 + tone b * tone e) * wint (dec p e t) (offset p) * form a t := by
  let s := dec p e t
  have hd := decode_data p e t
  have hs : wint s (offset p) * wint s (offset p) = 1 := by
    rcases wint_cases s (offset p) with h|h <;> simp [h]
  simp only [zband,synth,form,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hv : valid p i
  · have h1 : wint s (thin (rhs p i)) = wint s (thin (lhs p i)) * tone e := by
      rw [← hd.1,← wint_right,← (coordinate_data p i hv).1,mix_cancel]
    have h2 : signAt t i = wint s (thin (lhs p i)) * wint s (offset p) := by
      rw [← hd.2,← (coordinate_data p i hv).2,wint_right]
    simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
    rw [h2]
    change wint s (thin (lhs p i)) * a i + wint s (thin (rhs p i)) *
      (tone b * a i) = (1 + tone b * tone e) * wint s (offset p) *
      (wint s (thin (lhs p i)) * wint s (offset p) * a i)
    rw [h1]
    linear_combination -(1 + tone b * tone e) * wint s (thin (lhs p i)) * a i * hs
  · simp [ha i (Bool.eq_false_iff.mpr hv)]

theorem synth_support {p : Dir} {a : Slot → ℤ} (ha : lawful p a) (b : Bool) :
    marked (zband (synth p b a)) = (faceSupport a).image (dec p b) := by
  ext s
  obtain ⟨e,t,rfl⟩ := decode_surj p s
  rw [mem_marked,synth_value ha,mem_image]
  have hw := wint_cases (dec p e t) (offset p)
  constructor
  · intro h
    have he : b = e := by
      by_contra hn
      have hz : 1 + tone b * tone e = 0 := by cases b <;> cases e <;> first | exact False.elim (hn rfl) | decide
      rw [hz,zero_mul,zero_mul] at h
      exact h rfl
    subst e
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,fun hh => h (by rw [hh,mul_zero])⟩,rfl⟩
  · rintro ⟨v,hv,he⟩
    have hb : (b,v) = (e,t) := decode_injective p he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hb
    have hk := (mem_filter.mp hv).2
    have hu : 1 + tone b * tone b ≠ 0 := by cases b <;> decide
    exact mul_ne_zero (mul_ne_zero hu (by omega)) hk

end AegisOmega.Transfer.Small
