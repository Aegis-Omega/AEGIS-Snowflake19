/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Recovery

/-! A linear decoder with an explicit entrywise noise bound. Its matrix and
row sums are independent of the dimension of the reference. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 540000
set_option maxRecDepth 22000

namespace Response
open Matrix Contrast
open scoped ComplexOrder

def decoder (M : Finset H) (c : ℝ) : Matrix Col Row ℂ :=
  let A := matrix M c
  (64:ℂ) • ((Aᴴ * A)⁻¹ * Aᴴ)

theorem recover_slice {M : Finset H} {c : ℝ} (hr : Regular M c)
    {D : Type*} [Fintype D] [DecidableEq D] (ρ : Matrix (L × D) (L × D) ℂ) (i j : D) :
    decoder M c *ᵥ (fun p => reading true M ρ c (p.1,i) (p.2,j)) = slice ρ i j := by
  have hu := (exact_rank M c).mpr hr
  rw [gram_eval] at hu
  have h : (64:ℂ) • (fun p : Row => reading true M ρ c (p.1,i) (p.2,j))
      = matrix M c *ᵥ slice ρ i j := by
    funext ⟨s,t⟩
    exact (response M c ρ i j s t).symm
  dsimp only [decoder]
  rw [smul_mulVec,← mulVec_smul,h,mulVec_mulVec,Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hu),one_mulVec]

theorem perturbation {M : Finset H} {c : ℝ} (hr : Regular M c)
    {D : Type*} [Fintype D] [DecidableEq D] (ρ : Matrix (L × D) (L × D) ℂ)
    (i j : D) (z : Row → ℂ) {δ : ℝ}
    (he : ∀ p : Row, ‖z p - reading true M ρ c (p.1,i) (p.2,j)‖ ≤ δ)
    (x : Col) :
    ‖(decoder M c *ᵥ z) x - ρ (x.1,i) (x.2,j)‖ ≤ (∑ p, ‖decoder M c x p‖) * δ := by
  let y : Row → ℂ := fun p => reading true M ρ c (p.1,i) (p.2,j)
  have h := congrFun (recover_slice hr ρ i j) x
  change (decoder M c *ᵥ y) x = ρ (x.1,i) (x.2,j) at h
  rw [← h,← Pi.sub_apply,← mulVec_sub,Finset.sum_mul]
  simp only [Matrix.mulVec,dotProduct,Pi.sub_apply]
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro p _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (he p) (norm_nonneg _)

end Response
end AegisOmega.Transfer

