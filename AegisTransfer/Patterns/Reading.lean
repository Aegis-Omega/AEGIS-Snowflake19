/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Count

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

/-- The same two finite sets test the scalar and the two tensor models. -/
def Usable (M : Finset H) := M ∉ bad16 ∧ M ∉ bad17

theorem usable_iff {M : Finset H} (hM : M.card ≤ 17) :
    Usable M ↔ Separates M := by
  have h := (full_catalogue hM false zero_lt_one le_rfl).symm.trans
    (collision_iff (by omega : M.card ≤ 21) false zero_lt_one le_rfl)
  rw [Usable, ← not_or, h,not_not]

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem usable_state {M : Finset H} (hM : M.card ≤ 21) (hm : Separates M)
    (b : Bool) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {ρ : Matrix (L × D) (L × D) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    Identifies b M c (receive b M c (encodeJoint thin ∅ ρ)) ρ := by
  have hi := transfer_rank (D:=D) hM hm hc hc1 b
  let f := fun X : Matrix (L × D) (L × D) ℂ => receive b M c (encodeJoint thin ∅ X)
  have hY : (f ρ).PosSemidef := receive_positive b M hc.le hc1 (hp.mul_mul_conjTranspose_same _)
  have hn : (f ρ).trace ≠ 0 := by
    intro h0
    have h1 : f ρ = f ((0:ℂ) • ρ) := by
      change f ρ = receive _ _ _ (encodeJoint _ _ (_ • _))
      rw [receive_scale,zero_smul]
      exact hY.trace_eq_zero_iff.mp h0
    have h2 : ρ = (0:ℂ) • ρ := hi h1
    rw [zero_smul] at h2
    rw [h2,trace_zero] at ht
    exact zero_ne_one ht
  have hle : (f ρ).trace ≤ 1 := by
    have heq : (f ρ).trace = (receive false M c (encodeJoint thin ∅ ρ)).trace := by
      cases b
      · rfl
      · unfold Matrix.trace
        exact sum_congr rfl fun i _ => receive_same M c _ i.1 i.2 i.2
    rw [heq,receive,ite_eq_right (by decide : false ≠ true),evolve_formula thin c ρ 6 le_rfl,
      mask_frame]
    have h := trace_split thin_injective M (damp thin c 6 ρ)
    rw [damp_trace,ht] at h
    have hps : (encodeJoint thin (univ \ M) (damp thin c 6 ρ)).PosSemidef :=
      (damp_positive thin_injective hp hc.le hc1).mul_mul_conjTranspose_same _
    exact (le_add_of_nonneg_right hps.trace_nonneg).trans h.le
  refine ⟨lt_of_le_of_ne hY.trace_nonneg (Ne.symm hn),hle,
    hY.smul (inv_nonneg.mpr hY.trace_nonneg),?_,?_⟩
  · exact (trace_smul _ (f ρ)).trans (inv_mul_cancel₀ hn)
  · intro σ hσ he
    have h : (f σ).trace⁻¹ • σ = (f ρ).trace⁻¹ • ρ := by
      apply hi
      dsimp only
      rw [receive_scale,receive_scale]
      exact he
    have he' := congrArg Matrix.trace h
    rw [trace_smul,trace_smul,ht,hσ,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at he'
    rw [he'] at h
    exact smul_right_injective _ (inv_ne_zero hn) h

end AegisOmega.Transfer
