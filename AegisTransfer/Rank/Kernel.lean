/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.Diagonal

/-! Scalar kernel of the physical second lift. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.Resonance.RankFive
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def quiet (X : Matrix L L ℂ) : Prop :=
    Response.matrix lost (1/3) *ᵥ (fun p => X p.1 p.2) = 0

theorem quiet_at {X : Matrix L L ℂ} (hx : quiet X) (i j : L) :
    (∑ x, ∑ y, (signAt (sampled i) x:ℂ) * (signAt (sampled j) y:ℂ) *
       ((↑((1:ℝ)/3):ℂ) ^ (if sampled i = sampled j then gapBits thin x y else 3)) * X x y) = 0 := by
  have h := congrFun hx (sampled i, sampled j)
  simpa only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Response.coefficient,sizes.2.1,
    or_self,↓reduceIte,sign_cast,Pi.zero_apply] using h

theorem quiet_off {X : Matrix L L ℂ} (hx : quiet X) (i j : L) (hij : i ≠ j) :
    inBasis X i j = 0 := by
  have h := quiet_at hx i j
  simp only [samples_ne i j hij,↓reduceIte] at h
  apply mul_right_cancel₀ (show (↑((1:ℝ)/3):ℂ)^3 ≠ 0 from by push_cast; norm_num)
  rw [zero_mul,inBasis_apply,← h]
  simp only [Finset.sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem quiet_diag {X : Matrix L L ℂ} (hx : quiet X) :
    inBasis X = diagonal (fun i => inBasis X i i) := by
  ext i j : 1
  rw [diagonal_apply]
  split
  · next h => subst j; rfl
  · next h => exact quiet_off hx _ _ h

theorem recover_entry {X : Matrix L L ℂ} (hx : quiet X) (x y : L) :
    64 * X x y = ∑ j, ((back x j : ℂ) * (back y j : ℂ)) * inBasis X j j := by
  have h := congrArg (fun Z : Matrix L L ℂ => Z x y) (change_back X).symm
  rw [quiet_diag hx] at h
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.diagonal_apply,
    dual,Matrix.of_apply,conjTranspose_apply,star_intCast,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,↓reduceIte] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  ring

def coeff (i x y : L) : ℂ :=
  (signAt (sampled i) x : ℂ) * (signAt (sampled i) y : ℂ) * 3^(4-gapBits thin x y)

theorem row_sum (i j : L) :
    (table i j : ℂ) = ∑ x, ∑ y, coeff i x y * ((back x j:ℂ)*(back y j:ℂ)) := by
  rw [← original_rows]
  simp only [calcEntry,coeff,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]

theorem diagonal_response {X : Matrix L L ℂ} (hx : quiet X) (i : L) :
    (∑ j, (table i j:ℂ) * inBasis X j j) = 0 := by
  have h := quiet_at hx i i
  simp only [↓reduceIte,scale] at h
  calc
    _ = ∑ x, ∑ y, coeff i x y * (∑ j, (back x j : ℂ) * (back y j : ℂ) * inBasis X j j) := by
      simp only [row_sum,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
    _ = (81*64:ℂ) * (∑ x, ∑ y, (signAt (sampled i) x:ℂ) * (signAt (sampled i) y:ℂ) *
        (3^(4-gapBits thin x y)/81) * X x y) := by
      simp only [← recover_entry hx,Finset.mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      unfold coeff
      ring
    _ = 0 := by rw [h,mul_zero]

theorem line {X : Matrix L L ℂ} (hx : quiet X) : X = (inBasis X 10 10 / 32) • G := by
  apply recover
  have e := direction (z:=fun j => inBasis X j j) (diagonal_response hx)
  have hc (c : ℂ) : inBasis (c • G) = c • inBasis G := by
    simp [inBasis]
  rw [hc,basis_g]
  ext i j : 1
  rw [Matrix.smul_apply,smul_eq_mul,diagonal_apply]
  split
  · next h => subst j; rw [e i];ring
  · next h => rw [quiet_off hx i j h,mul_zero]

theorem quiet_g : quiet G := by
  funext ⟨s,t⟩
  change (Response.matrix lost (1/3) *ᵥ Response.slice (solo G) () ()) (s,t) = 0
  rw [Response.response,null]
  simp

theorem kernel_iff (X : Matrix L L ℂ) : quiet X ↔ ∃ z : ℂ, X = z • G := by
  refine ⟨fun h => ⟨_,line h⟩, ?_⟩
  rintro ⟨z,rfl⟩
  change Response.matrix lost (1/3) *ᵥ (z • (fun p => G p.1 p.2)) = 0
  rw [Matrix.mulVec_smul,show Response.matrix lost (1/3) *ᵥ
      (fun p => G p.1 p.2) = 0 from quiet_g,smul_zero]

end AegisOmega.Transfer.Resonance.RankFive
