/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Reconstruction

/-! Exact sensitivity at the nearest 11-bit dyadic to the exceptional contrast.
The integer diagonal uses 2048^4 to clear all powers at once. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace Resonance
open Matrix Contrast
open scoped ComplexOrder

def measured (s : H) : ℤ :=
  ∑ x, ∑ y, signAt s x * signAt s y * 683 ^ gapBits thin x y *
    2048^(4-gapBits thin x y) * diff x y

theorem exact_measurements : diff 5 15 = 18 ∧ 49 ∉ lost ∧ measured 49 = 147731484824 ∧
    ∀ s : H, s ∉ lost → -147731484824 ≤ measured s ∧ measured s ≤ 147731484824 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro s
  fin_cases s <;> as_aux_lemma => decide

theorem scale_dyadic (x y : L) :
    (↑((683:ℝ)/2048):ℂ)^gapBits thin x y =
    (683:ℂ)^gapBits thin x y * 2048^(4-gapBits thin x y) / 2048^4 := by
  push_cast
  rw [div_pow,eq_div_iff (by positivity : (2048:ℂ)^4 ≠ 0)]
  rw [show (2048:ℂ)^4 = 2048^gapBits thin x y * 2048^(4-gapBits thin x y) from
    (by rw [← pow_add,Nat.add_sub_of_le (diameter_four x y)]),← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

theorem diagonal_entry (s : H) :
    evolve (683/2048) (encodeJoint thin ∅ (solo G)) 6 (s,()) (s,()) =
      (measured s:ℂ) / (2048^4*64) := by
  rw [evolve_formula _ _ _ _ le_rfl,frame_formula]
  simp only [measured,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,sign_cast,
    Finset.sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [damp_entry,scale_dyadic,G,solo,submatrix_apply,of_apply]
  ring

def ratio : ℝ := 147731484824 / (2048^4*64)

theorem bound (s t : H) :
    ‖reading true lost (solo G) (683/2048) (s,()) (t,())‖ ≤ ratio := by
  have hn : 0 ≤ ratio := by unfold ratio;positivity
  by_cases h : s ∈ lost ∨ t ∈ lost
  · simpa [reading,receive,cut,h] using hn
  obtain ⟨hs,ht⟩ := not_or.mp h
  by_cases e : s = t
  · subst t
    have hb : |(measured s:ℝ)| ≤ 147731484824 := by
      rw [abs_le]
      exact_mod_cast exact_measurements.2.2.2 s hs
    simp only [reading,receive,cut,of_apply,h,↓reduceIte,secondLift,diagonal_entry,norm_div,ratio]
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
      norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right hb (by positivity)
  · simpa [reading,receive,cut,h,secondLift,e,entry_zero hs ht e] using hn

end Resonance
end AegisOmega.Transfer

