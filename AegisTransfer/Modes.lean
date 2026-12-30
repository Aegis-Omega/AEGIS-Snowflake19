/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Diameter

/-! The first six-bit evolution of AEGIS Quantum 56, page 2.
At each site the two terms are identity and simultaneous translation
of row and column. With contrast c the flip probability is (1-c)/2. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix CleanRH.BaguaH64V1
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

def unitBit (k : ℕ) : H := ⟨(2^k) % 64, Nat.mod_lt _ (by decide)⟩
def counted (n : ℕ) (a : H) := popc n a.val
theorem bit_step : ∀ k : Fin 6, ∀ a : H,
    counted (k.val+1) a = counted k.val a +
      (if odd a.val (unitBit k.val).val then 1 else 0) := by decide

theorem factor_step (c : ℝ) (k : ℕ) (hk : k < 6) (x y : H) :
    (((1+c)/2 : ℝ):ℂ) * (c:ℂ)^counted k (mix x y) +
    (((1-c)/2 : ℝ):ℂ) * ((W (unitBit k) x : ℂ) * (W (unitBit k) y : ℂ)) *
      (c:ℂ)^counted k (mix x y) = (c:ℂ)^counted (k+1) (mix x y) := by
  rw [← Complex.ofReal_mul, ← W_mix, show counted (k+1) (mix x y) = _ from
    bit_step ⟨k,hk⟩ (mix x y),pow_add]
  unfold W AegisOmega.KernelMean.Packet.Dyadic.baguaValue
  simp only [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  split <;> push_cast <;> ring

variable {D : Type*}

def kick (c : ℝ) (k : ℕ) (Y : Matrix (H × D) (H × D) ℂ) :
    Matrix (H × D) (H × D) ℂ :=
  Matrix.of fun i j =>
    (((1+c)/2 : ℝ):ℂ) * Y i j + (((1-c)/2 : ℝ):ℂ) *
      Y (mix (unitBit k) i.1, i.2) (mix (unitBit k) j.1, j.2)

def evolve (c : ℝ) (Y : Matrix (H × D) (H × D) ℂ) :
    ℕ → Matrix (H × D) (H × D) ℂ
  | 0 => Y
  | k+1 => kick c k (evolve c Y k)

def damp (e : L → H) (c : ℝ) (k : ℕ) (ρ : Matrix (L × D) (L × D) ℂ) :=
  Matrix.of fun i j => (c:ℂ)^counted k (mix (e i.1) (e j.1)) * ρ i j

theorem damp_entry (e : L → H) (c : ℝ) (ρ : Matrix (L × D) (L × D) ℂ)
    (i j : L × D) :
    damp e c 6 ρ i j = (c:ℂ)^gapBits e i.1 j.1 * ρ i j := rfl

theorem damp_inverse (e : L → H) {c : ℝ} (hc : c ≠ 0) (ρ : Matrix (L × D) (L × D) ℂ) :
    damp e c⁻¹ 6 (damp e c 6 ρ) = ρ := by
  ext i j : 1
  rw [damp_entry, damp_entry, Complex.ofReal_inv, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc)),one_mul]

variable [Fintype D] [DecidableEq D]

theorem frame_formula (e : L → H) (ρ : Matrix (L × D) (L × D) ℂ) (s t : H) (i j : D) :
    encodeJoint e ∅ ρ (s,i) (t,j) =
      ∑ x : L, ∑ y : L, (W s (e x) : ℂ) * (W t (e y) : ℂ) * ρ (x,i) (y,j) / 64 := by
  unfold encodeJoint liftOp extendBy
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
    conjTranspose_apply,frame,of_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    Complex.star_def,apply_ite (starRingEnd ℂ),Complex.conj_ofReal,coef,notMem_empty,↓reduceIte]
  simp [Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem evolve_formula (e : L → H) (c : ℝ) (ρ : Matrix (L × D) (L × D) ℂ)
    (k : ℕ) (hk : k ≤ 6) :
    evolve c (encodeJoint e ∅ ρ) k = encodeJoint e ∅ (damp e c k ρ) := by
  induction k with
  | zero =>
    have hz : damp e c 0 ρ = ρ := by ext i j : 1; simp [damp,counted,popc]
    rw [hz,evolve]
  | succ k ih =>
    rw [evolve,ih (by omega)]
    ext ⟨s,i⟩ ⟨t,j⟩ : 1
    rw [kick,of_apply]
    simp only [frame_formula,Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [damp,of_apply,mix_W,Complex.ofReal_mul]
    rw [← factor_step c k (by omega)]
    ring

end AegisOmega.Transfer
