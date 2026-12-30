/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Criterion

/-! AEGIS Quantum 56, second lift. Diagonal blocks follow the same six flips.
Off-diagonal blocks are multiplied by z. In the unit-rate model z = c³. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 900000

def walk (c : ℝ) : ℕ → Mixer
  | 0 => fun z => z
  | k+1 => fun z s =>
      (((1+c)/2:ℝ):ℂ) * walk c k z s +
      (((1-c)/2:ℝ):ℂ) * walk c k z (mix (unitBit k) s)

theorem walk_homogeneous (c : ℝ) (k : ℕ) : Homogeneous (walk c k) := by
  induction k with
  | zero => intro a z i; rfl
  | succ k ih =>
    intro a z i
    simp only [walk, ih a z]
    ring

theorem walk_sub (c : ℝ) (k : ℕ) (x y : H → ℂ) (s : H) :
    walk c k (fun t => x t - y t) s = walk c k x s - walk c k y s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [walk, ih]
    ring

theorem walk_stay {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (k : ℕ)
    (z : H → ℂ) (hz : ∀ s, 0 ≤ (z s).re) (s : H) :
    ((1+c)/2)^k * (z s).re ≤ (walk c k z s).re := by
  induction k generalizing s with
  | zero => simp [walk]
  | succ k ih =>
    rw [pow_succ',mul_assoc,walk]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (ih s) (by positivity)) ?_
    exact mul_nonneg (by linarith) ((mul_nonneg (by positivity) (hz _)).trans (ih _))

theorem walk_detects {M : Finset H} (hm : M.card ≤ 15) {c : ℝ} (hc : 0 ≤ c)
    (hc1 : c ≤ 1) (k : ℕ) : Detects M (walk c k) := by
  apply (detects_iff hm (walk_homogeneous c k)).mpr
  rintro s ⟨z,hz⟩
  refine ⟨s,hz.1,?_⟩
  have hp (t : H) : 0 ≤ (pilot M s t).re := by unfold pilot; split <;> simp
  have h := walk_stay hc hc1 k _ hp s
  have hs : (pilot M s s).re = 1 := by simp [pilot]
  rw [hs,mul_one] at h
  intro hn
  rw [hn,Complex.zero_re] at h
  exact (not_le.mpr (by positivity)) h

variable {D : Type*}

theorem walk_diagonal (c : ℝ) (k : ℕ) (Y : Matrix (H × D) (H × D) ℂ)
    (s : H) (i j : D) :
    evolve c Y k (s,i) (s,j) = walk c k (fun t => Y (t,i) (t,j)) s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [evolve,kick,of_apply,walk,ih]

def secondLift (c : ℝ) (z : ℂ) (Y : Matrix (H × D) (H × D) ℂ) :=
  Matrix.of fun i j => if i.1 = j.1 then evolve c Y 6 i j else z * Y i j

theorem diagonal_agrees (c : ℝ) (z : ℂ) (Y : Matrix (H × D) (H × D) ℂ) (s : H) (i j : D) :
    secondLift c z Y (s,i) (s,j) = evolve c Y 6 (s,i) (s,j) := by
  simp [secondLift]

theorem second_sub (c : ℝ) (z : ℂ) (Y X : Matrix (H × D) (H × D) ℂ) :
    secondLift c z (Y-X) = secondLift c z Y - secondLift c z X := by
  ext ⟨s,i⟩ ⟨t,j⟩ : 1
  by_cases h : s = t
  · subst t
    simp only [Matrix.sub_apply,diagonal_agrees,walk_diagonal]
    exact walk_sub c 6 (fun u => Y (u,i) (u,j)) (fun u => X (u,i) (u,j)) s
  · simp [secondLift,h,mul_sub]

end AegisOmega.Transfer
