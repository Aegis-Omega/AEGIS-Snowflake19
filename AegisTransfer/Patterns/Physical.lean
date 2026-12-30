/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.NullBlock

/-! An exceptional physical contrast. Squaring I ± G and normalizing gives
two different density matrices, including equality of the success masses. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 580000
set_option maxRecDepth 22000

namespace Resonance
open Matrix Contrast
open scoped ComplexOrder

def plus : Matrix L L ℂ := (1+G) * (1+G)ᴴ
def minus : Matrix L L ℂ := (1-G) * (1-G)ᴴ

theorem difference : plus - minus = (4:ℂ) • G := by
  simp only [plus,minus,conjTranspose_add,conjTranspose_sub,conjTranspose_one,hermitian,
    add_mul,sub_mul,mul_add,mul_sub,one_mul,mul_one]
  ext i j : 1
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem traces : plus.trace = minus.trace ∧ plus ≠ minus ∧ plus.trace ≠ 0 := by
  have ht := congrArg Matrix.trace difference
  rw [trace_sub,trace_smul,traceless,smul_zero,sub_eq_zero] at ht
  have hn : plus ≠ minus := by
    intro he
    have eq := difference
    rw [he,sub_self] at eq
    exact nonzero ((smul_eq_zero.mp eq.symm).resolve_left (by norm_num))
  refine ⟨ht,hn,fun h => hn ?_⟩
  have hp : plus.PosSemidef := posSemidef_self_mul_conjTranspose _
  have hq : minus.PosSemidef := posSemidef_self_mul_conjTranspose _
  exact (hp.trace_eq_zero_iff.mp h).trans (hq.trace_eq_zero_iff.mp (ht.symm.trans h)).symm

theorem same_reading : reading true lost (solo plus) (1/3) = reading true lost (solo minus) (1/3) := by
  have hs : solo plus - solo minus = (4:ℂ) • solo G := by
    rw [show solo plus - solo minus = solo (plus - minus) from rfl,difference]
    rfl
  have he : reading true lost (solo plus - solo minus) (1/3) = 0 := by
    rw [hs,reading,receive_scale,show receive _ _ _ _ = 0 from null,smul_zero]
  apply sub_eq_zero.mp
  rw [← he]
  simp only [reading,receive,↓reduceIte,encoded_sub,second_sub]
  ext i j : 1
  simp only [Matrix.sub_apply,cut,of_apply]
  split <;> simp

theorem density {Y : Matrix L L ℂ} (hp : Y.PosSemidef) (ht : Y.trace = plus.trace) :
    (plus.trace⁻¹ • solo Y).PosSemidef ∧ (plus.trace⁻¹ • solo Y).trace = 1 := by
  have he : solo (plus.trace⁻¹ • Y) = plus.trace⁻¹ • solo Y := rfl
  rw [← he]
  apply solo_state (hp.smul (inv_nonneg.mpr (ht ▸ hp.trace_nonneg)))
  rw [trace_smul,ht,smul_eq_mul,inv_mul_cancel₀ traces.2.2]

theorem collision : Collision thin true lost (1/3) := by
  obtain ⟨hp,ht⟩ := density (Y:=plus) (posSemidef_self_mul_conjTranspose _) rfl
  obtain ⟨hq,hu⟩ := density (Y:=minus) (posSemidef_self_mul_conjTranspose _) traces.1.symm
  refine ⟨_,_,hp,hq,ht,hu,?_,?_⟩
  · exact (smul_right_injective _ (inv_ne_zero traces.2.2)).ne (solo_injective.ne traces.2.1)
  · rw [receive_scale,receive_scale]
    exact congrArg (fun Y => plus.trace⁻¹ • Y) same_reading

theorem physical_failure : lost.card = 44 ∧ Separates lost ∧ Collision thin true lost (1/3) ∧
    (∀ c : ℝ, 0 < c → ¬Collision thin false lost c) ∧ ¬Collision thin true lost 1 := by
  refine ⟨sizes.1,separates,collision,?_,?_⟩
  · rintro c hc ⟨ρ,σ,_,_,_,_,hne,he⟩
    exact hne (injective_false separates hc.ne' he)
  · rintro ⟨ρ,σ,_,_,_,_,hne,he⟩
    change reading true lost ρ 1 = reading true lost σ 1 at he
    rw [at_one true,at_one true] at he
    exact hne (injective_false separates one_ne_zero he)

end Resonance
end AegisOmega.Transfer

