/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Modes

/-! Survival of coherent information after independent bit flips followed by
puncturing. Classical reconstruction acts on matrix data and may amplify noise. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 950000

variable {D : Type*}

theorem kick_positive {Y : Matrix (H × D) (H × D) ℂ} (hy : Y.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (k : ℕ) : (kick c k Y).PosSemidef := by
  let f := fun z : H × D => (mix (unitBit k) z.1,z.2)
  have h1 : 0 ≤ (1+c)/2 := by positivity
  have h2 : 0 ≤ (1-c)/2 := by linarith
  have he : kick c k Y = ((1+c)/2 : ℝ) • Y + ((1-c)/2 : ℝ) • Y.submatrix f f := by
    ext i j : 1
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,Complex.real_smul]
    rfl
  rw [he]
  exact (hy.smul h1).add ((hy.submatrix f).smul h2)

theorem evolves_positive {Y : Matrix (H × D) (H × D) ℂ} (hy : Y.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (k : ℕ) : (evolve c Y k).PosSemidef := by
  induction k with
  | zero => exact hy
  | succ k ih => exact kick_positive ih hc hc1 k

def cut (M : Finset H) (Y : Matrix (H × D) (H × D) ℂ) :=
  Matrix.of fun i j => if i.1 ∈ M ∨ j.1 ∈ M then 0 else Y i j

def observed (M : Finset H) (c : ℝ) (Y : Matrix (H × D) (H × D) ℂ) :=
  cut M (evolve c Y 6)

def undo (M : Finset H) (hm : M.card ≤ 15) (c : ℝ) (Y : Matrix (H × D) (H × D) ℂ) :=
  damp thin c⁻¹ 6 (rebuildJoint M hm Y)

theorem damp_trace [Fintype D] (e : L → H) (ρ : Matrix (L × D) (L × D) ℂ) (c : ℝ) :
    (damp e c 6 ρ).trace = ρ.trace := by
  unfold Matrix.trace
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,diag_apply,damp_entry,gapBits,mix_same,show weight 0 = 0 from rfl,pow_zero,one_mul]

variable [Fintype D] [DecidableEq D]

theorem damp_positive {e : L → H} (he : Function.Injective e)
    {ρ : Matrix (L × D) (L × D) ℂ} (hp : ρ.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) : (damp e c 6 ρ).PosSemidef := by
  let A := extendBy (frame e ∅) D
  have h : (encodeJoint e ∅ ρ).PosSemidef := hp.mul_mul_conjTranspose_same A
  have h' := evolves_positive h hc hc1 6
  rw [evolve_formula e c ρ 6 le_rfl] at h'
  have hA : Aᴴ * A = 1 := extend_iso _ (frame_iso he) D
  rw [← lift_pull A hA (damp e c 6 ρ)]
  exact h'.conjTranspose_mul_mul_same A

theorem mask_frame (e : L → H) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) :
    cut M (encodeJoint e ∅ ρ) = encodeJoint e M ρ := by
  ext ⟨s,i⟩ ⟨t,j⟩ : 1
  have h (a : H) (b : D) (z : L × D) :
      extendBy (frame e M) D (a,b) z =
      (if a ∈ M then (0:ℂ) else 1) * extendBy (frame e ∅) D (a,b) z :=
    row_entry e M a b z.1 z.2
  by_cases hm : s ∈ M <;> by_cases hn : t ∈ M <;>
    simp [cut,encodeJoint,liftOp,Matrix.mul_apply,hm,hn,h]

/-- Erasure happens after the six flips. The known contrast is nonzero. -/
theorem undo_observed {M : Finset H} (hm : M.card ≤ 15) {c : ℝ} (hc : c ≠ 0)
    (ρ : Matrix (L × D) (L × D) ℂ) :
    undo M hm c (observed M c (encodeJoint thin ∅ ρ)) = ρ := by
  rw [undo,observed,evolve_formula thin c ρ 6 le_rfl,mask_frame,joint_recovery,damp_inverse _ hc]

theorem conditional_evolution {M : Finset H} (hm : M.card ≤ 15) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (ρ : Matrix (L × D) (L × D) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let Y := observed M c (encodeJoint thin ∅ ρ)
    0 < Y.trace ∧ Y.trace ≤ 1 ∧ (normalized Y).PosSemidef ∧
    (normalized Y).trace = 1 ∧
    damp thin c⁻¹ 6 (normalized (rebuildJoint M hm (normalized Y))) = ρ := by
  dsimp only [observed]
  rw [evolve_formula thin c ρ 6 le_rfl,mask_frame]
  obtain ⟨h1,h2,h3,h4,h5⟩ :=
    retained_state hm _ (damp_positive thin_injective hp hc.le hc1) ((damp_trace _ _ _).trans ht)
  exact ⟨h1,h2,h3,h4,by rw [h5,damp_inverse thin hc.ne']⟩

end AegisOmega.Transfer
