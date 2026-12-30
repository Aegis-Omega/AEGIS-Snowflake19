/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Sensitivity

/-! A lower bound on the entrywise inverse Lipschitz constant for raw readings.
The same pair is indistinguishable at 1/3. Both inputs are trace-one PSD states. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

namespace Resonance
open Matrix Contrast
open scoped ComplexOrder

theorem propagate {ρ σ : Matrix (L × Unit) (L × Unit) ℂ} {u : ℂ}
    (he : ρ - σ = u • solo G) (c : ℝ) :
    reading true lost ρ c - reading true lost σ c = u • reading true lost (solo G) c := by
  have ee : reading true lost (ρ-σ) c = u • reading true lost (solo G) c := by
    rw [he,reading,receive_scale]
    rfl
  rw [← ee]
  simp only [reading,receive,↓reduceIte,encoded_sub,second_sub]
  ext i j : 1
  simp only [Matrix.sub_apply,cut,of_apply]
  split <;> simp

theorem witness :
    ∃ (ρ σ : Matrix (L × Unit) (L × Unit) ℂ) (δ : ℝ),
      ρ.PosSemidef ∧ σ.PosSemidef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧
      reading true lost ρ (1/3) = reading true lost σ (1/3) ∧
      0 < δ ∧ (∀ i j, ‖reading true lost ρ (683/2048) i j -
          reading true lost σ (683/2048) i j‖ ≤ δ) ∧
      137182 * δ < ‖ρ (5,()) (15,()) - σ (5,()) (15,())‖ := by
  let u := plus.trace⁻¹ * 4
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (mul_ne_zero (inv_ne_zero traces.2.2) (by norm_num))
  have hd : plus.trace⁻¹ • solo plus - plus.trace⁻¹ • solo minus = u • solo G := by
    rw [← smul_sub,show solo plus - solo minus = solo (plus - minus) from rfl,difference]
    exact (mul_smul _ _ _).symm
  obtain ⟨hp,ht⟩ := density (Y:=plus) (posSemidef_self_mul_conjTranspose _) rfl
  obtain ⟨hq,hr⟩ := density (Y:=minus) (posSemidef_self_mul_conjTranspose _) traces.1.symm
  refine ⟨_,_,‖u‖ * ratio,hp,hq,ht,hr,?_,mul_pos hu (by unfold ratio;positivity),?_,?_⟩
  · rw [← sub_eq_zero,propagate hd,null,smul_zero]
  · rintro ⟨s,⟨⟩⟩ ⟨t,⟨⟩⟩
    rw [← Matrix.sub_apply,propagate hd,Matrix.smul_apply,smul_eq_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (bound s t) hu.le
  · rw [← Matrix.sub_apply,hd,Matrix.smul_apply,smul_eq_mul,norm_mul u (solo G (5,()) (15,()))]
    have hr' : solo G (5,()) (15,()) = 18 := by
      simp [solo,G,exact_measurements.1]
    rw [hr',Complex.norm_ofNat,mul_left_comm]
    exact mul_lt_mul_of_pos_left (show 137182 * ratio < (18:ℝ) by norm_num [ratio]) hu

end Resonance
end AegisOmega.Transfer

