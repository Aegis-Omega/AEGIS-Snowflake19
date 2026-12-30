/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Edge

/-! Every list of 19 different Walsh columns loses a state distinction
for a particular 16-mask deletion. The list of erased rows is independent
of the choice of lift and of the contrast. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000

theorem coherent_failure (e : L → H) {M : Finset H} {v : L → ℝ}
    (hv : ∀ s ∉ M, band e v s = 0) (j : L) {c : ℝ} (hc : c ≠ 0) :
    let w := precomp e j c v
    receive false M c (encodeJoint e ∅ (solo (pure w j)ᵀ)) =
    receive false M c (encodeJoint e ∅ (solo (pure w j))) := by
  intro w
  have h : encodeJoint e M (solo (pure v j)) = encodeJoint e M (solo (pure v j)ᵀ) := by
    ext ⟨s,i⟩ ⟨t,l⟩ : 1
    rw [solo_frame,solo_frame,hidden hv]
  have hsub (A B : Matrix (L × Unit) (L × Unit) ℂ) :
      encodeJoint e M (A-B) = encodeJoint e M A - encodeJoint e M B := by
    simp only [encodeJoint,liftOp,Matrix.mul_sub,Matrix.sub_mul]
  have hmul (a : ℂ) (A : Matrix (L × Unit) (L × Unit) ℂ) :
      encodeJoint e M (a • A) = a • encodeJoint e M A := by
    simp only [encodeJoint,liftOp,Matrix.mul_smul,Matrix.smul_mul]
  simp only [receive,Bool.false_eq_true,↓reduceIte,evolve_formula e c _ 6 le_rfl,mask_frame]
  symm
  apply sub_eq_zero.mp
  rw [← hsub,show damp e c 6 (solo (pure w j)) - damp e c 6 (solo (pure w j)ᵀ) = _
      from phase_scaling e j hc v,hmul,hsub,h,sub_self,smul_zero]

def Collision (e : L → H) (b : Bool) (M : Finset H) (c : ℝ) :=
  ∃ ρ σ : Matrix (L × Unit) (L × Unit) ℂ, ρ.PosSemidef ∧ σ.PosSemidef ∧
    ρ.trace = 1 ∧ σ.trace = 1 ∧ ρ ≠ σ ∧
    receive b M c (encodeJoint e ∅ ρ) = receive b M c (encodeJoint e ∅ σ)

theorem by_phase {e : L → H} {b : Bool} {M : Finset H} {c : ℝ}
    {w : L → ℝ} {x j : L} (hx : w x ≠ 0) (hne : x ≠ j)
    (he : receive b M c (encodeJoint e ∅ (solo (pure w j)ᵀ)) =
          receive b M c (encodeJoint e ∅ (solo (pure w j)))) : Collision e b M c := by
  obtain ⟨hp,ht⟩ := pure_state w j
  have h1 := solo_state hp ht
  have h2 := solo_state hp.transpose ((trace_transpose _).trans ht)
  exact ⟨_,_,h1.1,h2.1,h1.2,h2.2,solo_injective.ne (pure_ne hx hne),he.symm⟩

theorem sharp_channels {e : L → H} (he : Function.Injective e) :
    ∃ M : Finset H, M.card = 16 ∧ ∀ b : Bool, ∀ c : ℝ, 0 < c → Collision e b M c := by
  obtain ⟨v,hv,hs⟩ := obstruction_16 he
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
  obtain ⟨j,hj⟩ := (by decide : ∀ y : L, ∃ j : L, y ≠ j) x
  let M := nonzeroMasks (band e v)
  have h0 : ∀ s ∉ M, band e v s = 0 := by simp [M,nonzeroMasks]
  refine ⟨M,hs,fun b c hc => ?_⟩
  cases b
  · have h1 : precomp e j c v x ≠ 0 := div_ne_zero hx (pow_ne_zero _ hc.ne')
    exact by_phase h1 hj (coherent_failure e h0 j hc.ne')
  · exact by_phase hx hj (passive_failure e h0 j c)

/-- At zero contrast no erasure is needed to lose a phase. -/
theorem zero_contrast (b : Bool) : Collision thin b ∅ 0 := by
  let v : L → ℝ := fun _ => 1
  refine by_phase (w := v) (x := 0) (j := 1) one_ne_zero (by decide) ?_
  let ρ := pure v 1
  have h : damp thin 0 6 (solo ρᵀ) = damp thin 0 6 (solo ρ) := by
    ext ⟨x,i⟩ ⟨y,j⟩ : 1
    by_cases hx : x = y
    · subst y; rfl
    · rw [dead_mode hx,dead_mode hx]
  have he : evolve 0 (encodeJoint thin ∅ (solo ρᵀ)) 6 =
      evolve 0 (encodeJoint thin ∅ (solo ρ)) 6 := by
    rw [evolve_formula thin 0 _ 6 le_rfl,evolve_formula thin 0 (solo ρ) 6 le_rfl,h]
  cases b
  · exact congrArg (cut ∅) he
  · change receive true ∅ 0 (encodeJoint thin ∅ (solo ρᵀ)) =
      receive true ∅ 0 (encodeJoint thin ∅ (solo ρ))
    ext i j : 1
    simp [receive,cut,secondLift,he]

end AegisOmega.Transfer
