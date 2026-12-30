/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.Certificate

/-! A basis change and a one-dimensional residual space. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.Resonance.RankFive
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def basis : Matrix L L ℂ := Matrix.of fun i j => (signAt (sampled i) j : ℂ)
def dual : Matrix L L ℂ := Matrix.of fun i j => (back i j : ℂ)
def inBasis (X : Matrix L L ℂ) := basis * X * basisᴴ

theorem basis_inverse : dual * basis = (8:ℂ) • (1 : Matrix L L ℂ) := by
  ext i j : 1
  have h := congrArg (fun z : ℤ => (z:ℂ)) (undo_int i j)
  simpa [dual,basis,Matrix.mul_apply,Matrix.one_apply,mul_ite] using h

theorem change_back (X : Matrix L L ℂ) :
    dual * inBasis X * dualᴴ = (64:ℂ) • X := by
  calc
    _ = (dual * basis) * X * (dual * basis)ᴴ := by simp [inBasis,Matrix.mul_assoc]
    _ = _ := by
      rw [basis_inverse]
      simp [smul_smul]
      norm_num

theorem recover {X Y : Matrix L L ℂ} (h : inBasis X = inBasis Y) : X = Y := by
  have he := congrArg (fun B => dual * B * dualᴴ) h
  rw [change_back,change_back] at he
  exact smul_right_injective _ (by norm_num : (64:ℂ) ≠ 0) he

theorem inBasis_apply (X : Matrix L L ℂ) (i j : L) :
    inBasis X i j =
      ∑ x, ∑ y, (signAt (sampled i) x:ℂ) * (signAt (sampled j) y:ℂ) * X x y := by
  simp only [inBasis,basis,Matrix.mul_apply,of_apply,conjTranspose_apply,star_intCast,
    Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem basis_g_entry (i j : L) :
    inBasis G i j = (plain (sampled i) (sampled j) : ℂ) := by
  rw [inBasis_apply]
  simp only [plain,G,of_apply,Int.cast_sum,Int.cast_mul,Finset.mul_sum,mul_assoc]

theorem basis_g : inBasis G = diagonal fun i => (32:ℂ) * (weight i:ℂ) := by
  ext i j : 1
  rw [basis_g_entry, Matrix.diagonal_apply]
  split
  · subst j
    rw [diag_g]
    push_cast
    rfl
  · next h =>
      rw [unshifted _ (sizes.2.1 _) _ (sizes.2.1 _) (samples_ne _ _ h), Int.cast_zero]

theorem direction {z : L → ℂ} (hz : ∀ i, (∑ j : L, (table i j : ℂ) * z j) = 0) :
    ∀ i, z i = (weight i : ℂ) * z 10 := by
  intro i
  have h (j : L) := congrArg (fun m : ℤ => (m:ℂ)) (relation i j)
  simp only [Int.cast_mul,Int.cast_sum,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero] at h
  have h0 : (price:ℂ) * (z i - (weight i:ℂ) * z 10) = 0 := by
    calc
      _ = ∑ j, ((price:ℂ) * ((if i = j then 1 else 0) -
            (weight i : ℂ) * (if j = 10 then 1 else 0))) * z j := by
        simp [mul_assoc,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_sub]
      _ = ∑ k, (checkRow i k : ℂ) * (∑ j, (table k j:ℂ) * z j) := by
        simp only [← h, Finset.sum_mul, Finset.mul_sum,mul_assoc]
        rw [sum_comm]
      _ = 0 := by simp [hz]
  exact sub_eq_zero.mp <| (mul_eq_zero.mp h0).resolve_left (by norm_num [price])

end AegisOmega.Transfer.Resonance.RankFive
