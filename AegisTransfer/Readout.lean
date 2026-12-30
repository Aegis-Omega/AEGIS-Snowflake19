/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Tensor
public import AegisTransfer.Primes

/-! Compatibility of amplitude transport with the two old conventions for
normalization, and recovery after a parity projection. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset AegisOmega.KernelMean.Packet.Dyadic CleanRH.Snowflake19
open scoped Matrix Kronecker ComplexOrder
set_option maxHeartbeats 760000

theorem pad_walsh (s : H) (u : L → ℝ) :
    (∑ i, W s i * pad u i) = ∑ x, W s (encode x) * u x := by
  refine (Fintype.sum_of_injective encode encode_injective _ _ ?_ ?_).symm
  · intro i hi
    rw [pad_other u i hi, mul_zero]
  · intro x
    rw [pad_encode]

theorem pack_walsh (s : H) (u : Pictures) :
    baguaAverage (pack u) s =
    (∑ x, W s (encode x) * u (parity s) (encoding.symm x)) / 64 := by
  have shift (v : L → ℝ) :
      (∑ i, W s i * pad v (mix 63 i)) = W s 63 * ∑ x, W s (encode x) * v x := by
    have h := Equiv.sum_comp (translate 63) (fun i => W s i * pad v (mix 63 i))
    change (∑ i, W s (mix 63 i) * pad v (mix 63 (mix 63 i))) = _ at h
    rw [← h]
    simp only [W_mix,mix_cancel,mul_assoc]
    rw [← mul_sum, pad_walsh]
  change (∑ i, W s i * (pad (halfPair u false) i +
    pad (halfPair u true) (mix 63 i))) / 64 = _
  simp only [mul_add, sum_add_distrib]
  rw [shift, pad_walsh, parity_sign, mul_sum, ← sum_add_distrib]
  apply congrArg (· / (64:ℝ))
  refine sum_congr rfl fun x _ => ?_
  cases parity s <;> simp only [halfPair,sign,Bool.false_eq_true,↓reduceIte] <;> ring

/-- Exact commuting diagram from the weighted arithmetic amplitudes to each
tensor frame. Off-sector coefficients are zeroed, not copied. -/
theorem pack_amplitudes (u : Pictures) (b : Bool) (s : H) :
    ((half b).mulVec (fun x => (u b (encoding.symm x) : ℂ))) s =
      if parity s = b then
        8 * (Real.sqrt 2 : ℂ) * (baguaAverage (pack u) s : ℂ) else 0 := by
  rw [pack_walsh, mulVec, dotProduct]
  by_cases hs : parity s = b
  · simp only [hs, ↓reduceIte, half, filtered, of_apply, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    exact sum_congr rfl fun x _ => by ring
  · simp [half, filtered, hs]

def keep (b : Bool) : Matrix H H ℂ :=
  Matrix.diagonal fun s => if parity s = b then 1 else 0

theorem split_amplitude (b : Bool) :
    half b = (Real.sqrt 2 : ℂ) • (keep b * full) := by
  ext s i : 1
  rw [Matrix.smul_apply, keep, diagonal_mul]
  simp only [half, full, filtered, of_apply, smul_eq_mul]
  split <;> ring

theorem separated (b c : Bool) (h : b ≠ c) : (half b)ᴴ * half c = 0 := by
  ext i j : 1
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine sum_eq_zero fun s _ => ?_
  rw [conjTranspose_apply]
  by_cases hs : parity s = b
  · have ht : s ∉ sector c := by simp [hs,h]
    rw [half_support _ _ ht, mul_zero]
  · rw [half_support _ s (by simpa only [mem_sector] using hs), star_zero, zero_mul]

theorem scaled_lift {I J : Type*} [Fintype I] (A : Matrix J I ℂ) (ρ : Matrix I I ℂ) :
    liftOp ((Real.sqrt 2 : ℂ) • A) ρ = (2:ℂ) • liftOp A ρ := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [liftOp, Matrix.smul_mul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, liftOp]

theorem lift_comp {I J K : Type*} [Fintype I] [Fintype J]
    (A : Matrix K J ℂ) (B : Matrix J I ℂ) (ρ : Matrix I I ℂ) :
    liftOp (A*B) ρ = liftOp A (liftOp B ρ) := by
  simp only [liftOp, conjTranspose_mul, Matrix.mul_assoc]

def branch (b : Bool) {D : Type*} [Fintype D] [DecidableEq D]
    (ρ : Matrix (L × D) (L × D) ℂ) :=
  liftOp (extendBy (keep b) D) (liftOp (extendBy full D) ρ)

theorem branch_eq (b : Bool) {D : Type*} [Fintype D] [DecidableEq D]
    (ρ : Matrix (L × D) (L × D) ℂ) :
    (2:ℂ) • branch b ρ = liftOp (extendBy (half b) D) ρ := by
  have h : extendBy (half b) D =
      (Real.sqrt 2 : ℂ) • (extendBy (keep b) D * extendBy full D) := by
    unfold extendBy
    rw [split_amplitude, smul_kronecker, ← mul_kronecker_mul, Matrix.one_mul]
  rw [h, scaled_lift, lift_comp, branch]

/-- The factor of two is the conditioning on a branch of probability one half. -/
theorem recover_branch (b : Bool) {D : Type*} [Fintype D] [DecidableEq D]
    (ρ : Matrix (L × D) (L × D) ℂ) :
    (branch b ρ).trace = ρ.trace / 2 ∧
    pullOp (extendBy (half b) D) ((2:ℂ) • branch b ρ) = ρ := by
  obtain ⟨h1,h2,_⟩ := tensor_reconstruction b D ρ
  refine ⟨?_, by rw [branch_eq, h1]⟩
  rw [← branch_eq, trace_smul, smul_eq_mul] at h2
  exact (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr (by rw [mul_comm]; exact h2)

end AegisOmega.Transfer
