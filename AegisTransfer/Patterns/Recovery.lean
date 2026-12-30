/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.ArithmeticGuard

/-! Uniform calibration and exact normalized recovery for arbitrary finite references. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

open Matrix Contrast
open scoped ComplexOrder

/-- On one reference-free block, before division by the surviving mass. -/
def Regular (M : Finset H) (c : ℝ) : Prop :=
  Function.Injective (fun ρ : Matrix (L × Unit) (L × Unit) ℂ => reading true M ρ c)

theorem decisive (M : Finset H) (b : Bool) : Collision thin b M (683/2048) ↔ ¬Separates M := by
  have hc : (0:ℝ) < 683/2048 := by norm_num
  refine ⟨?_,fun h => scalar_obstruction h b hc⟩
  rintro ⟨ρ,σ,_,_,_,_,hne,he⟩ hm
  cases b
  · exact hne (injective_false hm hc.ne' he)
  · exact hne (Response.from_matrix ((Response.nonsingular _ _).mp (Response.dyadic hm)) he)

theorem every_lift {M : Finset H} (hm : Separates M) {c : ℝ} (hc : 0 < c)
    (b : Bool) (hr : b = true → Regular M c) {D : Type*} [Fintype D] [DecidableEq D] :
    Function.Injective (fun ρ : Matrix (L × D) (L × D) ℂ => reading b M ρ c) := by
  cases b
  · exact injective_false hm hc.ne'
  · exact Response.from_matrix (Response.to_matrix (hr rfl))

theorem recover_regular {M : Finset H} (hm : Separates M) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (b : Bool) (hr : b = true → Regular M c) {D : Type*} [Fintype D] [DecidableEq D]
    {ρ : Matrix (L × D) (L × D) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    Identifies b M c (reading b M ρ c) ρ := by
  have hi := every_lift hm hc b hr (D:=D)
  have hY : (reading b M ρ c).PosSemidef :=
    receive_positive b M hc.le hc1 (hp.mul_mul_conjTranspose_same _)
  have hn := survives hm b hp ht hc hc1
  have hle : (reading b M ρ c).trace ≤ 1 := by
    rw [trace_same,reading,receive,ite_eq_right Bool.false_ne_true,
      evolve_formula thin c ρ 6 le_rfl,mask_frame]
    have h := trace_split thin_injective M (damp thin c 6 ρ)
    rw [damp_trace,ht] at h
    exact (le_add_of_nonneg_right ((damp_positive thin_injective hp hc.le hc1).mul_mul_conjTranspose_same
      (extendBy (frame thin (univ \ M)) D)).trace_nonneg).trans h.le
  refine ⟨lt_of_le_of_ne hY.trace_nonneg (Ne.symm hn),hle,
    hY.smul (inv_nonneg.mpr hY.trace_nonneg),?_,?_⟩
  · exact (trace_smul _ _).trans (inv_mul_cancel₀ hn)
  · intro σ hσ he
    have h : (reading b M σ c).trace⁻¹ • σ = (reading b M ρ c).trace⁻¹ • ρ := by
      apply hi
      dsimp only [reading]
      rw [receive_scale,receive_scale]
      exact he
    have h' := congrArg Matrix.trace h
    rw [trace_smul,trace_smul,ht,hσ,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h'
    rw [h'] at h
    exact smul_right_injective _ (inv_ne_zero hn) h

theorem uniform_recovery (M : Finset H) (hm : Separates M) (b : Bool)
    {D : Type*} [Fintype D] [DecidableEq D] {ρ : Matrix (L × D) (L × D) ℂ}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    Identifies b M (683/2048) (reading b M ρ (683/2048)) ρ :=
  recover_regular hm (by norm_num) (by norm_num) b (fun _ =>
    (Response.exact_rank _ _).mp (Response.dyadic hm)) hp ht

end AegisOmega.Transfer

