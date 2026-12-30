/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Return

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem from_blocks {ρ σ : Matrix (L × D) (L × D) ℂ}
    (h : ∀ i j : D, ∀ s t, encodeJoint thin ∅ (ρ-σ) (s,i) (t,j) = 0) : ρ = σ := by
  have hz : encodeJoint thin ∅ (ρ-σ) = 0 := by
    ext ⟨s,i⟩ ⟨t,j⟩ : 1
    exact h i j s t
  rw [encoded_sub,sub_eq_zero] at hz
  have h' := congrArg (rebuildJoint ∅ (by simp)) hz
  exact (joint_recovery (M := ∅) (by simp) ρ).symm.trans
    (h'.trans (joint_recovery (M := ∅) (by simp) σ))

/-- Separate scalar identifiability and the diagonal response.
For simultaneous translations, the raw scalar criterion works for every mask.
For the other lift it suffices to test the possible one-point profiles. -/
theorem universal_receive {M : Finset H} (hm : Separates M) {c : ℝ} (hc : c ≠ 0)
    (b : Bool) (hdiag : b = true → Detects M (walk c 6)) :
    Function.Injective (fun ρ : Matrix (L × D) (L × D) ℂ =>
      receive b M c (encodeJoint thin ∅ ρ)) := by
  intro ρ σ he
  cases b
  · simp only [receive,Bool.false_eq_true,↓reduceIte,evolve_formula _ _ _ 6 le_rfl] at he
    have h : damp thin c 6 ρ = damp thin c 6 σ := by
      apply from_blocks
      intro i j
      refine rectangle_zero hm (source_block _ i j) ?_
      intro s hs t ht
      have eq := congrArg (fun X : Matrix (H × D) (H × D) ℂ => X (s,i) (t,j)) he
      rw [encoded_sub,Matrix.sub_apply,sub_eq_zero]
      simpa only [cut,of_apply,hs,ht,or_self,↓reduceIte] using eq
    rw [← damp_inverse thin hc ρ,h,damp_inverse thin hc]
  · simp only [receive,↓reduceIte] at he
    apply from_blocks
    intro i j
    let Y := encodeJoint thin ∅ (ρ-σ)
    have h0 (s t : H) (hs : s ∉ M) (ht : t ∉ M) :
        secondLift c ((c:ℂ)^3) Y (s,i) (t,j) = 0 := by
      have eq := congrArg (fun X : Matrix (H × D) (H × D) ℂ => X (s,i) (t,j)) he
      rw [show Y = _ from encoded_sub ρ σ,second_sub,Matrix.sub_apply,sub_eq_zero]
      simpa only [cut,of_apply,hs,ht,or_self,↓reduceIte] using eq
    apply hdiag rfl _ (source_block _ i j)
    · intro s hs t ht hst
      have h := h0 s t hs ht
      rw [secondLift,of_apply,ite_eq_right hst] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc))
    · intro u hu
      change walk c 6 (fun v => Y (v,i) (v,j)) u = 0
      rw [← walk_diagonal, ← diagonal_agrees c ((c:ℂ)^3)]
      exact h0 u u hu hu

theorem transfer_rank {M : Finset H} (hn : M.card ≤ 21) (hm : Separates M)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (b : Bool) :
    Function.Injective (fun ρ : Matrix (L × D) (L × D) ℂ =>
      receive b M c (encodeJoint thin ∅ ρ)) :=
  universal_receive hm hc.ne' b fun _ =>
    (profile_iff hn hm (walk_homogeneous c 6)).mpr (walk_sees M hc.le hc1 6)

omit [Fintype D] [DecidableEq D] in
theorem real_witness {M : Finset H} (h : ¬ Separates M) :
    ∃ v : L → ℝ, (∃ x, v x ≠ 0) ∧ ∀ s ∉ M, band thin v s = 0 := by
  unfold Separates at h
  push Not at h
  obtain ⟨z,⟨v,rfl⟩,hz,i,hi⟩ := h
  have hn : ∃ x, v x ≠ 0 := by
    by_contra! h0
    exact hi (by simp [wave,h0])
  obtain ⟨x,hx⟩ := hn
  by_cases a : (v x).re = 0
  · have b : (v x).im ≠ 0 := fun t => hx (Complex.ext a t)
    refine ⟨fun y => (v y).im,⟨x,b⟩,fun s hs => ?_⟩
    simpa [wave,band,Complex.im_sum,Complex.mul_im] using congrArg Complex.im (hz s hs)
  · refine ⟨fun y => (v y).re,⟨x,a⟩,fun s hs => ?_⟩
    simpa [wave,band,Complex.re_sum,Complex.mul_re] using congrArg Complex.re (hz s hs)

omit [Fintype D] [DecidableEq D] in
theorem scalar_obstruction {M : Finset H} (h : ¬ Separates M) (b : Bool)
    {c : ℝ} (hc : 0 < c) : Collision thin b M c := by
  obtain ⟨v,⟨x,hx⟩,hs⟩ := real_witness h
  obtain ⟨j,hj⟩ := (by decide : ∀ y : L, ∃ j : L, y ≠ j) x
  cases b
  · have h1 : precomp thin j c v x ≠ 0 := div_ne_zero hx (pow_ne_zero _ hc.ne')
    exact by_phase h1 hj (coherent_failure thin hs j hc.ne')
  · exact by_phase hx hj (passive_failure thin hs j c)

/-- A single rank test characterizes success or failure in both physical
models up to and including twenty-one erased coordinates. -/
theorem collision_iff {M : Finset H} (hn : M.card ≤ 21) (b : Bool)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Collision thin b M c ↔ ¬ Separates M := by
  refine ⟨?_,fun hf => scalar_obstruction hf b hc⟩
  rintro ⟨ρ,σ,_,_,_,_,hne,he⟩ hm
  exact hne (transfer_rank hn hm hc hc1 b he)

end AegisOmega.Transfer
