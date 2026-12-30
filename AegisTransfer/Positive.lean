/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.TwoLifts

/-! The scalar comparison c³ ≤ ((1+c)/2)⁶ supplies positivity of the
second lift on every joint system. This is the finite six-site formula. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 900000
variable {D : Type*}

theorem stay_positive {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {Y : Matrix (H × D) (H × D) ℂ} (hy : Y.PosSemidef) (k : ℕ) :
    (evolve c Y k - (((1+c)/2)^k : ℝ) • Y).PosSemidef := by
  induction k with
  | zero => simpa [evolve] using (PosSemidef.zero : (0 : Matrix (H × D) (H × D) ℂ).PosSemidef)
  | succ k ih =>
    let f := fun z : H × D => (mix (unitBit k) z.1,z.2)
    let U := evolve c Y k
    have h : evolve c Y (k+1) = ((1+c)/2 : ℝ) • U + ((1-c)/2 : ℝ) • U.submatrix f f := by
      ext i j : 1
      rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,Complex.real_smul]
      rfl
    rw [h,pow_succ',←smul_smul,add_sub_right_comm,← smul_sub]
    have hs : 0 ≤ (1+c)/2 := by positivity
    have ht : 0 ≤ (1-c)/2 := by linarith
    exact (ih.smul hs).add (((evolves_positive hy hc hc1 k).submatrix f).smul ht)

theorem cube_remainder {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {Y : Matrix (H × D) (H × D) ℂ} (hy : Y.PosSemidef) :
    (evolve c Y 6 - (c^3:ℝ) • Y).PosSemidef := by
  have he : c^3 ≤ ((1+c)/2)^6 := by
    rw [show (6:ℕ) = 2*3 from rfl,pow_mul]
    exact pow_le_pow_left₀ hc (by nlinarith [sq_nonneg (1-c)]) 3
  have h := (stay_positive hc hc1 hy 6).add (hy.smul (sub_nonneg.mpr he))
  rwa [sub_smul,sub_add_sub_cancel] at h

variable [Fintype D] [DecidableEq D]

theorem cut_positive (M : Finset H) {Y : Matrix (H × D) (H × D) ℂ} (hy : Y.PosSemidef) :
    (cut M Y).PosSemidef := by
  let k := fun i : H × D => if i.1 ∈ M then (0:ℂ) else 1
  have h : cut M Y = diagonal k * Y * (diagonal k)ᴴ := by
    ext i j : 1
    rw [diagonal_conjTranspose,mul_diagonal,diagonal_mul]
    by_cases hi : i.1 ∈ M <;> by_cases hj : j.1 ∈ M <;> simp [cut,k,hi,hj]
  rw [h]
  exact hy.mul_mul_conjTranspose_same _

theorem second_positive {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {Y : Matrix (H × D) (H × D) ℂ} (hy : Y.PosSemidef) :
    (secondLift c ((c:ℂ)^3) Y).PosSemidef := by
  let B := evolve c Y 6 - (c^3:ℝ) • Y
  have h : secondLift c ((c:ℂ)^3) Y =
      (c^3:ℝ) • Y + ∑ t : H, cut (univ.erase t) B := by
    ext i j : 1
    rw [Matrix.add_apply, Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_pow,
      secondLift,of_apply]
    rw [sum_eq_single_of_mem i.1 (mem_univ _)]
    · by_cases he : i.1 = j.1
      · simp [he,B,cut,Complex.real_smul]
      · simp [he,Ne.symm he,cut]
    · intro t _ ht
      simp [cut,Ne.symm ht]
  rw [h]
  exact (hy.smul (show 0 ≤ c^3 by positivity)).add
    (Matrix.posSemidef_sum _ fun _ _ => cut_positive _ (cube_remainder hc hc1 hy))

end AegisOmega.Transfer
