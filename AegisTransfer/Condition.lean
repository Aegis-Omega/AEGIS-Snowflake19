/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Phase

/-! Conditional output. The decoder need not be told the scalar mass lost
through the discarded rows. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 850000

def normalized {I : Type*} [Fintype I] (A : Matrix I I ℂ) := A.trace⁻¹ • A

theorem frame_iso {e : L → H} (he : Function.Injective e) :
    (frame e ∅)ᴴ * frame e ∅ = 1 := by
  ext x y : 1
  rw [real_frame, Matrix.mul_apply, Matrix.one_apply]
  have hw := congrArg (fun r : ℝ => (r:ℂ)) (W_gram (e x) (e y))
  simp only [he.eq_iff, Complex.ofReal_sum, Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_zero,Complex.ofReal_ofNat] at hw
  simp only [transpose_apply,frame,of_apply,coef,notMem_empty,↓reduceIte,Complex.ofReal_div,
    Complex.ofReal_ofNat,div_mul_div_comm,← Finset.sum_div,hw]
  split <;> norm_num

section
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem complement_frame (e : L → H) (M : Finset H) (s : H) (x : L) :
    frame e M s x = (if s ∈ M then (0:ℂ) else 1) * frame e ∅ s x := by
  by_cases h : s ∈ M <;> simp [frame,coef,h]

omit [Fintype D] in
theorem row_entry (e : L → H) (M : Finset H) (s : H) (i : D) (x : L) (j : D) :
    extendBy (frame e M) D (s,i) (x,j) =
      (if s ∈ M then (0:ℂ) else 1) * extendBy (frame e ∅) D (s,i) (x,j) := by
  unfold extendBy
  rw [kronecker_apply,kronecker_apply,complement_frame e M,mul_assoc]

theorem trace_split {e : L → H} (he : Function.Injective e) (M : Finset H)
    (ρ : Matrix (L × D) (L × D) ℂ) :
    (encodeJoint e M ρ).trace + (encodeJoint e (univ \ M) ρ).trace = ρ.trace := by
  have h := lift_trace (extendBy _ D) (extend_iso _ (frame_iso he) D) ρ
  refine Eq.trans ?_ h
  rw [Matrix.trace,Matrix.trace,Matrix.trace,← Finset.sum_add_distrib]
  refine sum_congr rfl fun ⟨s,i⟩ _ => ?_
  by_cases hs : s ∈ M
  · have h1 : ∀ z, extendBy (frame e M) D (s,i) z = 0 :=
      fun ⟨x,j⟩ => by rw [row_entry]; simp [hs]
    have h2 : ∀ z, extendBy (frame e (univ \ M)) D (s,i) z = extendBy (frame e ∅) D (s,i) z :=
      fun ⟨x,j⟩ => by rw [row_entry e (univ \ M)]; simp [hs]
    simp [diag_apply,encodeJoint,liftOp,Matrix.mul_apply,h1,h2]
  · have h1 : ∀ z, extendBy (frame e (univ \ M)) D (s,i) z = 0 :=
      fun ⟨x,j⟩ => by rw [row_entry]; simp [hs]
    have h2 : ∀ z, extendBy (frame e M) D (s,i) z = extendBy (frame e ∅) D (s,i) z :=
      fun ⟨x,j⟩ => by rw [row_entry e M]; simp [hs]
    simp [diag_apply,encodeJoint,liftOp,Matrix.mul_apply,h1,h2]

theorem joint_scale {M : Finset H} (hm : M.card ≤ 15) (z : ℂ)
    (ρ : Matrix (L × D) (L × D) ℂ) :
    rebuildJoint M hm (z • encodeJoint thin M ρ) = z • ρ := by
  have he : z • encodeJoint thin M ρ = encodeJoint thin M (z • ρ) := by
    rw [encodeJoint,encodeJoint,liftOp,liftOp,Matrix.mul_smul,Matrix.smul_mul]
  rw [he,joint_recovery]

theorem retained_state {M : Finset H} (hm : M.card ≤ 15)
    (ρ : Matrix (L × D) (L × D) ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let Y := encodeJoint thin M ρ
    0 < Y.trace ∧ Y.trace ≤ 1 ∧ (normalized Y).PosSemidef ∧ (normalized Y).trace = 1 ∧
    normalized (rebuildJoint M hm (normalized Y)) = ρ := by
  let Y := encodeJoint thin M ρ
  have hps (N : Finset H) : (encodeJoint thin N ρ).PosSemidef :=
    hp.mul_mul_conjTranspose_same _
  have hne : Y.trace ≠ 0 := by
    intro h0
    have he : encodeJoint thin M ρ = encodeJoint thin M 0 := by
      rw [(hps M).trace_eq_zero_iff.mp h0]
      simp [encodeJoint,liftOp]
    have h := congrArg (rebuildJoint M hm) he
    rw [joint_recovery,joint_recovery] at h
    rw [h,trace_zero] at ht
    exact zero_ne_one ht
  have hnn : 0 ≤ Y.trace := (hps M).trace_nonneg
  have hb : Y.trace ≤ 1 := by
    have h := trace_split thin_injective M ρ
    rw [ht] at h
    exact (le_add_of_nonneg_right (hps (univ \ M)).trace_nonneg).trans h.le
  refine ⟨lt_of_le_of_ne hnn (Ne.symm hne),hb,?_,?_,?_⟩
  · exact (hps M).smul (inv_nonneg.mpr hnn)
  · exact (trace_smul _ Y).trans (inv_mul_cancel₀ hne)
  · dsimp only [normalized]
    rw [joint_scale hm,trace_smul,ht,smul_eq_mul,mul_one,inv_inv,smul_smul,
      mul_inv_cancel₀ hne,one_smul]
end
end AegisOmega.Transfer
