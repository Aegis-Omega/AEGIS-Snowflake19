/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Positive

/-! Either lift determines the input after up to 15 erased positions.
Conditional tomography only needs the normalized surviving state. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1200000
variable {D : Type*}

/-- false for simultaneous translations, true for the lift that damps
off-diagonals by the third power of the six-bit contrast. -/
def receive (b : Bool) (M : Finset H) (c : ℝ) (Y : Matrix (H × D) (H × D) ℂ) :=
  cut M (if b then secondLift c ((c:ℂ)^3) Y else evolve c Y 6)

theorem receive_same (M : Finset H) (c : ℝ) (Y : Matrix (H × D) (H × D) ℂ)
    (s : H) (i j : D) : receive true M c Y (s,i) (s,j) = receive false M c Y (s,i) (s,j) := by
  simp [receive,cut,secondLift]

variable [Fintype D] [DecidableEq D]

theorem receive_positive (b : Bool) (M : Finset H) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {Y : Matrix (H × D) (H × D) ℂ} (hp : Y.PosSemidef) :
    (receive b M c Y).PosSemidef := by
  cases b
  · exact cut_positive M (evolves_positive hp hc hc1 6)
  · exact cut_positive M (second_positive hc hc1 hp)

theorem receive_injective (b : Bool) {M : Finset H} (hm : M.card ≤ 15) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    Function.Injective (fun ρ : Matrix (L × D) (L × D) ℂ =>
      receive b M c (encodeJoint thin ∅ ρ)) := by
  cases b
  · intro ρ σ h
    exact (undo_observed hm hc.ne' ρ).symm.trans
      ((congrArg (undo M hm c) h).trans (undo_observed hm hc.ne' σ))
  · exact second_injective hm hc.le hc1 (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc.ne'))

theorem receive_scale (b : Bool) (M : Finset H) (c : ℝ) (a : ℂ)
    (ρ : Matrix (L × D) (L × D) ℂ) :
    receive b M c (encodeJoint thin ∅ (a • ρ)) = a • receive b M c (encodeJoint thin ∅ ρ) := by
  cases b
  · have h : damp thin c 6 (a • ρ) = a • damp thin c 6 ρ := by
      ext i j : 1
      simp only [damp_entry,Matrix.smul_apply,smul_eq_mul]
      ring
    change observed M c (encodeJoint thin ∅ (a • ρ)) = a • observed M c (encodeJoint thin ∅ ρ)
    rw [observed, observed, evolve_formula thin c _ 6 le_rfl, evolve_formula thin c ρ 6 le_rfl,
      mask_frame,mask_frame,h]
    simp only [encodeJoint,liftOp,Matrix.mul_smul,Matrix.smul_mul]
  · exact second_scale c ((c:ℂ)^3) a M ρ

theorem receive_mass (b : Bool) {M : Finset H} (hm : M.card ≤ 15) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    {ρ : Matrix (L × D) (L × D) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let Y := receive b M c (encodeJoint thin ∅ ρ)
    0 < Y.trace ∧ Y.trace ≤ 1 := by
  have h := conditional_evolution hm hc hc1 ρ hp ht
  have he : (receive b M c (encodeJoint thin ∅ ρ)).trace =
      (observed M c (encodeJoint thin ∅ ρ)).trace := by
    cases b
    · rfl
    · unfold Matrix.trace
      exact sum_congr rfl fun i _ => receive_same M c _ i.1 i.2 i.2
  dsimp only
  rw [he]
  exact ⟨h.1,h.2.1⟩

def Identifies (b : Bool) (M : Finset H) (c : ℝ)
    (Y : Matrix (H × D) (H × D) ℂ) (ρ : Matrix (L × D) (L × D) ℂ) :=
  0 < Y.trace ∧ Y.trace ≤ 1 ∧ (normalized Y).PosSemidef ∧ (normalized Y).trace = 1 ∧
  ∀ σ : Matrix (L × D) (L × D) ℂ, σ.trace = 1 →
    normalized (receive b M c (encodeJoint thin ∅ σ)) = normalized Y → σ = ρ

theorem receive_state (b : Bool) {M : Finset H} (hm : M.card ≤ 15) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    {ρ : Matrix (L × D) (L × D) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    Identifies b M c (receive b M c (encodeJoint thin ∅ ρ)) ρ := by
  let f := fun X : Matrix (L × D) (L × D) ℂ => receive b M c (encodeJoint thin ∅ X)
  have hY : (f ρ).PosSemidef :=
    receive_positive b M hc.le hc1 (hp.mul_mul_conjTranspose_same _)
  obtain ⟨h1,h2⟩ := receive_mass b hm hc hc1 hp ht
  have hne : (f ρ).trace ≠ 0 := h1.ne'
  refine ⟨h1,h2,hY.smul (inv_nonneg.mpr h1.le),?_,?_⟩
  · exact (trace_smul _ (f ρ)).trans (inv_mul_cancel₀ hne)
  · intro σ ht' he
    have heq : (f σ).trace⁻¹ • σ = (f ρ).trace⁻¹ • ρ := by
      apply receive_injective b hm hc hc1
      dsimp only
      rw [receive_scale,receive_scale]
      exact he
    have hsc := congrArg Matrix.trace heq
    rw [trace_smul,trace_smul,ht',ht,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hsc
    rw [hsc] at heq
    exact smul_right_injective _ (inv_ne_zero hne) heq

end AegisOmega.Transfer
