/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Patterns.Network
public import AegisTransfer.Patterns.Realizes

/-! How a missing complex direction produces physical states. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.PhysicalCriterion
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {M : Finset H} {c : ℝ}
abbrev Single := Matrix (L × Unit) (L × Unit) ℂ
abbrev viewAt (M : Finset H) (c : ℝ) (A : Single) := reading true M A c

theorem view_sub (M : Finset H) (c : ℝ) (X Y : Single) :
    viewAt M c (X - Y) = viewAt M c X - viewAt M c Y := by
  simp only [viewAt,reading,receive,↓reduceIte,encoded_sub,second_sub]
  ext i j : 1
  simp only [cut,of_apply,Matrix.sub_apply]
  split <;> simp

theorem view_scale (M : Finset H) (c : ℝ) (z : ℂ) (X : Single) :
    viewAt M c (z • X) = z • viewAt M c X := receive_scale _ _ _ _ _

theorem view_star (M : Finset H) (c : ℝ) (X : Single) :
    viewAt M c Xᴴ = (viewAt M c X)ᴴ := by
  ext ⟨s,i⟩ ⟨t,j⟩ : 1
  rw [conjTranspose_apply]
  apply mul_left_cancel₀ (by norm_num : (64:ℂ) ≠ 0)
  have e (x : ℂ) : 64 * star x = star (64 * x) := by simp [mul_comm]
  rw [e]
  unfold viewAt
  rw [← Response.response,← Response.response]
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Response.coefficient,
    star_sum,Response.slice,conjTranspose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp [or_comm,eq_comm,gap_symmetric,mul_comm,mul_left_comm,mul_assoc,apply_ite star]

/-- A lost complex direction supplies a lost Hermitian direction. -/
theorem hermitian_kernel (hn : ¬Regular M c) :
    ∃ X : Single, Xᴴ = X ∧ X ≠ 0 ∧ viewAt M c X = 0 := by
  unfold Regular Function.Injective at hn
  push Not at hn
  obtain ⟨A,B,h,hne⟩ := hn
  let X := A-B
  have hx : X ≠ 0 := sub_ne_zero.mpr hne
  have hz : viewAt M c X = 0 := (view_sub M c A B).trans (sub_eq_zero.mpr h)
  by_cases he : X = -Xᴴ
  · have hh : Xᴴ = -X := neg_eq_iff_eq_neg.mp he.symm
    refine ⟨Complex.I • X,?_,smul_ne_zero Complex.I_ne_zero hx,?_⟩
    · rw [conjTranspose_smul,hh,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]
    · rw [view_scale,hz,smul_zero]
  · refine ⟨X - (-1:ℂ) • Xᴴ,?_,?_,?_⟩
    · simp [add_comm]
    · simpa using sub_ne_zero.mpr he
    · rw [view_sub,view_scale,view_star,hz,conjTranspose_zero,smul_zero,sub_zero]

def blend (X : Single) : Single := (1+X) * (1+X)ᴴ + 1

theorem blend_positive (X : Single) : (blend X).PosSemidef :=
  (posSemidef_self_mul_conjTranspose _).add .one

theorem blend_trace (X : Single) : (blend X).trace ≠ 0 := by
  have h := (posSemidef_self_mul_conjTranspose (1+X)).trace_nonneg
  have hh : (0:ℂ) < (1 : Single).trace := by
    simp [Matrix.trace_one,L]
  unfold blend
  rw [Matrix.trace_add]
  exact ne_of_gt (add_pos_of_nonneg_of_pos h hh)

theorem blend_sub {X : Single} (h : Xᴴ = X) : blend X - blend (-X) = (4:ℂ) • X := by
  simp only [blend,conjTranspose_add,conjTranspose_neg,conjTranspose_one,h,
    add_mul,mul_add,one_mul,mul_one,neg_mul,mul_neg]
  ext i j : 1
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem pair (hn : ¬Regular M c) :
    ∃ A B : Single, A.PosSemidef ∧ B.PosSemidef ∧ A.trace ≠ 0 ∧ B.trace ≠ 0 ∧ A ≠ B ∧
      viewAt M c A = viewAt M c B := by
  obtain ⟨X,hx,hnz,h0⟩ := hermitian_kernel hn
  refine ⟨blend X,blend (-X),blend_positive _,blend_positive _,blend_trace _,blend_trace _,?_,?_⟩
  · exact sub_ne_zero.mp (by rw [blend_sub hx];exact smul_ne_zero (by norm_num) hnz)
  · rw [← sub_eq_zero,← view_sub,blend_sub hx,view_scale,h0,smul_zero]

end AegisOmega.Transfer.PhysicalCriterion
