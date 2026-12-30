/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Unified

/-! Deleting a Walsh coordinate of a matrix removes a row and a column.
Two applications of the amplitude decoder suffice, also for a reference system.
This is recovery of matrix data, without requiring a physical inverse channel. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset
open scoped Matrix Kronecker ComplexOrder
set_option maxHeartbeats 1000000

def coef (e : L → H) (M : Finset H) (s : H) (x : L) : ℝ :=
  if s ∈ M then 0 else W s (e x) / 8

def frame (e : L → H) (M : Finset H) : Matrix H L ℂ :=
  Matrix.of fun s x => (coef e M s x : ℂ)

theorem old_full : frame encode ∅ = full := by
  ext s x : 1
  simp [frame,coef,full,filtered]

theorem real_frame (e : L → H) (M : Finset H) :
    (frame e M)ᴴ = (frame e M)ᵀ := by
  ext x s : 1
  simp [frame]

def view (M : Finset H) (v : L → ℂ) (s : H) : ℂ :=
  ∑ x, (coef thin M s x : ℂ) * v x

def rebuild (M : Finset H) (hm : M.card ≤ 15) (z : H → ℂ) (x : L) : ℂ :=
  (repair M hm (fun s => 8 * (z s).re) x : ℂ) +
    (repair M hm (fun s => 8 * (z s).im) x : ℂ) * Complex.I

theorem rebuild_view {M : Finset H} (hm : M.card ≤ 15) (v : L → ℂ) :
    rebuild M hm (view M v) = v := by
  have ha (s : H) (hs : s ∉ M) : 8 * (view M v s).re = band thin (fun i => (v i).re) s := by
    simp only [view,Complex.re_sum,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,coef,hs,↓reduceIte,band,Finset.mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hb (s : H) (hs : s ∉ M) : 8 * (view M v s).im = band thin (fun i => (v i).im) s := by
    simp only [view,Complex.im_sum,Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,coef,hs,↓reduceIte,band,Finset.mul_sum]
    exact sum_congr rfl fun x _ => by ring
  funext i
  rw [rebuild,repair_exact hm ha,repair_exact hm hb,Complex.re_add_im]

section Ref
variable {D : Type*} [Fintype D] [DecidableEq D]

def encodeJoint (e : L → H) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) :=
  liftOp (extendBy (frame e M) D) ρ

omit [Fintype D] [DecidableEq D] in
def rebuildJoint (M : Finset H) (hm : M.card ≤ 15)
    (Y : Matrix (H × D) (H × D) ℂ) : Matrix (L × D) (L × D) ℂ :=
  Matrix.of fun i j =>
    rebuild M hm (fun t => rebuild M hm (fun s => Y (s,i.2) (t,j.2)) i.1) j.1

theorem view_twice (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ)
    (s t : H) (i j : D) :
    encodeJoint thin M ρ (s,i) (t,j) =
      view M (fun x => view M (fun y => ρ (x,i) (y,j)) t) s := by
  unfold encodeJoint liftOp extendBy
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    conjTranspose_apply,frame,of_apply, mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    Complex.star_def, apply_ite (starRingEnd ℂ), Complex.conj_ofReal, view]
  simp [mul_comm]

/-- Reconstruction is exact for arbitrary joint operators, including entangled states.
The unnormalized observed matrix retains all surviving coherences. -/
theorem joint_recovery {M : Finset H} (hm : M.card ≤ 15) (ρ : Matrix (L × D) (L × D) ℂ) :
    rebuildJoint M hm (encodeJoint thin M ρ) = ρ := by
  ext ⟨x,i⟩ ⟨y,j⟩ : 1
  simp only [rebuildJoint,of_apply,view_twice,rebuild_view hm]

end Ref
end AegisOmega.Transfer
