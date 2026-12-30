/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Walk

/-! Coded inversion of the second lift. Its diagonal may be mixed. A single
positive return probability detects even the last exceptional direction. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1100000

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem encoded_sub (ρ σ : Matrix (L × D) (L × D) ℂ) :
    encodeJoint thin ∅ (ρ-σ) = encodeJoint thin ∅ ρ - encodeJoint thin ∅ σ := by
  simp only [encodeJoint,liftOp,Matrix.mul_sub,Matrix.sub_mul]

theorem second_injective {M : Finset H} (hm : M.card ≤ 15) {c : ℝ} (hc : 0 ≤ c)
    (hc1 : c ≤ 1) {z : ℂ} (hz : z ≠ 0) :
    Function.Injective (fun ρ : Matrix (L × D) (L × D) ℂ =>
      cut M (secondLift c z (encodeJoint thin ∅ ρ))) := by
  intro ρ σ he
  dsimp only at he
  let Y := encodeJoint thin ∅ (ρ - σ)
  have h0 (s t : H) (hs : s ∉ M) (ht : t ∉ M) (i j : D) :
      secondLift c z Y (s,i) (t,j) = 0 := by
    have eq := congrArg (fun X : Matrix (H × D) (H × D) ℂ => X (s,i) (t,j)) he
    rw [show Y = _ from encoded_sub ρ σ,second_sub,Matrix.sub_apply,sub_eq_zero]
    simpa only [cut,of_apply,hs,ht,or_self,↓reduceIte] using eq
  have hZ : Y = 0 := by
    ext ⟨s,i⟩ ⟨t,j⟩ : 1
    let Z := fun u v => Y (u,i) (v,j)
    have hq : Quiet M Z := by
      intro u hu v hv huv
      have h := h0 u v hu hv i j
      rw [secondLift,of_apply,ite_eq_right huv] at h
      exact (mul_eq_zero.mp h).resolve_left hz
    have hd (u : H) (hu : u ∉ M) : walk c 6 (fun v => Z v v) u = 0 := by
      rw [show (fun v => Z v v) = (fun v => Y (v,i) (v,j)) from rfl,
        ← walk_diagonal, ← diagonal_agrees c z]
      exact h0 u u hu hu i j
    exact walk_detects hm hc hc1 6 Z (source_block (ρ-σ) i j) hq hd s t
  have h : encodeJoint thin ∅ ρ = encodeJoint thin ∅ σ :=
    sub_eq_zero.mp ((encoded_sub ρ σ).symm.trans hZ)
  have h' := congrArg (rebuildJoint ∅ (by simp)) h
  exact (joint_recovery (M := ∅) (by simp) ρ).symm.trans
    (h'.trans (joint_recovery (M := ∅) (by simp) σ))

theorem second_scale (c : ℝ) (z a : ℂ) (M : Finset H)
    (ρ : Matrix (L × D) (L × D) ℂ) :
    cut M (secondLift c z (encodeJoint thin ∅ (a • ρ))) =
    a • cut M (secondLift c z (encodeJoint thin ∅ ρ)) := by
  have h : encodeJoint thin ∅ (a • ρ) = a • encodeJoint thin ∅ ρ := by
    simp only [encodeJoint,liftOp,Matrix.mul_smul,Matrix.smul_mul]
  rw [h]
  ext ⟨s,i⟩ ⟨t,j⟩ : 1
  rw [Matrix.smul_apply,cut,of_apply,cut,of_apply,smul_eq_mul]
  split
  · rw [mul_zero]
  · by_cases hs : s = t
    · subst t
      simp only [diagonal_agrees,walk_diagonal,Matrix.smul_apply,smul_eq_mul,walk_homogeneous c 6 _ _ _]
    · simp [secondLift,hs,mul_left_comm]

omit [Fintype D] [DecidableEq D] in
/-- At zero contrast the decoded coherent evolution kills all off-diagonal modes. -/
theorem dead_mode {x y : L} (hxy : x ≠ y) (i j : D)
    (ρ : Matrix (L × D) (L × D) ℂ) :
    damp thin 0 6 ρ (x,i) (y,j) = 0 := by
  have h0 : gapBits thin x y ≠ 0 := (by decide : ∀ x y, x ≠ y → gapBits thin x y ≠ 0) x y hxy
  rw [damp_entry,Complex.ofReal_zero,zero_pow h0, zero_mul]

end AegisOmega.Transfer
