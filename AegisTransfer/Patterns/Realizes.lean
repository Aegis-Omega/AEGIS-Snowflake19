/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Patterns.Profiles
public import AegisTransfer.Patterns.Recovery

/-! Connect the simultaneous profile test in the word space to the actual
linear reading on a source block. Both directions use the given frame. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.Profiles
open Finset Matrix Contrast
open scoped Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

def projector : Matrix H H ℂ := frame thin ∅ * (frame thin ∅)ᴴ

theorem word_fixed {z : H → ℂ} (hw : Word z) : projector *ᵥ z = z := by
  obtain ⟨v,rfl⟩ := hw
  have he : wave v = frame thin ∅ *ᵥ (fun x => 8 * v x) := by
    funext s
    simp only [mulVec,dotProduct,wave,frame,of_apply,coef,notMem_empty,↓reduceIte,
      Complex.ofReal_div,Complex.ofReal_ofNat]
    exact sum_congr rfl fun x _ => by ring
  rw [he,mulVec_mulVec,projector,Matrix.mul_assoc,frame_iso thin_injective,Matrix.mul_one]

theorem realizes {Z : H → H → ℂ} (hb : Block Z) :
    ∃ ρ : Matrix (L × Unit) (L × Unit) ℂ,
      ∀ s t : H, encodeJoint thin ∅ ρ (s,()) (t,()) = Z s t := by
  let B : Matrix H H ℂ := Matrix.of Z
  have hl : projector * B = B := by
    ext s t : 1
    exact congrFun (word_fixed (hb.1 t)) s
  have hr : projector * Bᵀ = Bᵀ := by
    ext s t : 1
    exact congrFun (word_fixed (hb.2 t)) s
  have ht : projectorᵀ = projector := by
    unfold projector
    rw [real_frame,transpose_mul,transpose_transpose]
  have hr' := congrArg Matrix.transpose hr
  rw [transpose_mul,ht,transpose_transpose] at hr'
  have hf : liftOp (frame thin ∅) (pullOp (frame thin ∅) B) = B := by
    calc
      _ = projector * B * projector := by simp only [liftOp,pullOp,projector,Matrix.mul_assoc]
      _ = B := by rw [hl,hr']
  refine ⟨solo (pullOp (frame thin ∅) B),fun s t => ?_⟩
  rw [solo_frame,hf]
  rfl

/-- The quiet-block check is also necessary: each candidate comes from
an actual source matrix. No ancilla, positivity or trace constraint is used. -/
theorem regular_detects {M : Finset H} {c : ℝ} (hr : Regular M c) :
    Detects M (walk c 6) := by
  intro Z hb hq hdiag
  obtain ⟨ρ,hρ⟩ := realizes hb
  have hrho : reading true M ρ c = 0 := by
    ext ⟨s,⟨⟩⟩ ⟨t,⟨⟩⟩ : 1
    simp only [reading,receive,cut,of_apply,↓reduceIte,Matrix.zero_apply]
    by_cases hx : s ∈ M ∨ t ∈ M
    · exact ite_eq_left hx
    rw [ite_eq_right hx]
    obtain ⟨hs,ht⟩ := not_or.mp hx
    by_cases e : s = t
    · subst t
      rw [secondLift,of_apply,ite_eq_left rfl,walk_diagonal]
      simp only [hρ]
      exact hdiag s hs
    · rw [secondLift,of_apply,ite_eq_right e,hρ,hq s hs t ht e,mul_zero]
  have hzero : reading true M (0 : Matrix (L × Unit) (L × Unit) ℂ) c = 0 := by
    simpa only [reading,zero_smul] using receive_scale true M c 0 ρ
  have he : ρ = 0 := hr (hrho.trans hzero.symm)
  intro s t
  rw [← hρ,he]
  simp [encodeJoint,liftOp]

theorem regular_iff {M P : Finset H} {w : H → H → ℂ}
    (hm : Separates M) (h : ProfileFrame M P w) {c : ℝ} (hc : c ≠ 0) :
    Regular M c ↔ Resolves M P w (walk c 6) := by
  rw [← all_profiles hm h]
  exact ⟨regular_detects,fun hd => universal_receive hm hc true fun _ => hd⟩

theorem simultaneous_profiles (M : Finset H) (hm : Separates M) :
    ∃ (P : Finset H) (w : H → H → ℂ), ProfileFrame M P w ∧ P.card ≤ 19 ∧
      (∀ T, Detects M T ↔ Resolves M P w T) ∧
      ∀ c : ℝ, c ≠ 0 → (Regular M c ↔ Resolves M P w (walk c 6)) := by
  obtain ⟨P,w,h⟩ := choose_frame M
  exact ⟨P,w,h,count_pivots h,all_profiles hm h,fun _ hc => regular_iff hm h hc⟩

end AegisOmega.Transfer.Profiles
