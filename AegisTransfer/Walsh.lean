/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Geometry
public import AegisRobust.Statement

/-! The character is the one used in the published Prime–Walsh target.
We use its normalization, including the divisor 64 in `baguaAverage`. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open AegisOmega.KernelMean.Packet.Dyadic CleanRH.BaguaH64V1 Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

abbrev W := baguaValue

theorem pop_mix (n a b : ℕ) :
    popc n (a ^^^ b) % 2 = (popc n a + popc n b) % 2 := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [popc, Nat.xor_mod_two_eq, Nat.xor_div_two]
    specialize ih (a / 2) (b / 2)
    omega

theorem land_and (a b : ℕ) : a.land b = a &&& b := rfl

theorem W_symm (a b : H) : W a b = W b a := by
  unfold W baguaValue odd
  rw [land_and, land_and, Nat.and_comm b.val a.val]

theorem W_mix (s a b : H) : W s (mix a b) = W s a * W s b := by
  simp only [W, baguaValue, odd, mix, land_and, Nat.and_xor_distrib_right, pop_mix, beq_iff_eq]
  split_ifs <;> first | ring1 | omega

theorem mix_W (a b s : H) : W (mix a b) s = W a s * W b s := by
  rw [W_symm, W_mix, W_symm s a, W_symm s b]

@[simp] theorem W_zero (s : H) : W s 0 = 1 := by
  simp [W, baguaValue, odd, popc]

@[simp] theorem zero_W (s : H) : W 0 s = 1 := by rw [W_symm, W_zero]

theorem W_roll (s a : H) : W (roll s) (roll a) = W s a := by
  have h : ∀ x y : H, odd (roll x).val (roll y).val = odd x.val y.val := by decide
  simp only [W, baguaValue, h]

theorem W_sum (a : H) : (∑ s : H, W s a) = if a = 0 then 64 else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [H]
  rw [ite_eq_right ha]
  have witness : ∀ x : H, x ≠ 0 → ∃ s : H, odd x.val s.val = true := by decide
  obtain ⟨s, hs⟩ := witness a ha
  have h : W s a = -1 := by simp [W, baguaValue, hs]
  have e := Equiv.sum_comp (translate s) (fun i => W i a)
  change (∑ i : H, W (mix s i) a) = _ at e
  simp only [mix_W, h, neg_one_mul, sum_neg_distrib] at e
  linarith

theorem W_gram (a b : H) :
    (∑ s : H, W s a * W s b) = if a = b then 64 else 0 := by
  simp only [← W_mix, W_sum, mix_eq_zero]

def moment (w : H → ℝ) (t : H) : ℝ := ∑ s, W s t * w s

theorem inversion (w : H → ℝ) (s : H) :
    (∑ t, W s t * moment w t) = 64 * w s := by
  simp only [moment, mul_sum, ← mul_assoc]
  rw [sum_comm]
  have obs (i : H) : ∑ t, W s t * W i t = if s = i then 64 else 0 := by
    simp_rw [W_symm s, W_symm i]
    exact W_gram s i
  simp only [← sum_mul, obs]
  simp [ite_mul]

def parity (s : H) : Bool := odd 63 s.val
def sign (b : Bool) : ℝ := if b then -1 else 1
def sector (b : Bool) : Finset H := univ.filter fun s => parity s = b

@[simp] theorem mem_sector (b : Bool) (s : H) : s ∈ sector b ↔ parity s = b := by
  simp [sector]

theorem parity_roll (s : H) : parity (roll s) = parity s :=
  (by decide : ∀ x : H, parity (roll x) = parity x) s

theorem parity_sign (s : H) : W s 63 = sign (parity s) := rfl

theorem select (b : Bool) (s : H) :
    (if parity s = b then (2:ℝ) else 0) = 1 + sign b * W s 63 := by
  rw [parity_sign]
  cases b <;> cases parity s <;> norm_num [sign]

theorem half_sum (b : Bool) (f : H → ℝ) :
    2 * (∑ s ∈ sector b, f s) = (∑ s, f s) + sign b * ∑ s, W s 63 * f s := by
  rw [sector, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, ← one_add_mul, ← select]
  split <;> simp

theorem half_moment (b : Bool) (t : H) :
    2 * (∑ s ∈ sector b, W s t) =
      (if t = 0 then 64 else 0) + sign b * (if t = 63 then 64 else 0) := by
  rw [half_sum b (fun s => W s t), W_sum, W_gram]
  simp only [eq_comm (a := (63:H))]

@[simp] theorem sector_size (b : Bool) : (sector b).card = 32 := by
  have h := half_moment b 0
  norm_num at h
  exact_mod_cast (show ((sector b).card : ℝ) = 32 by linarith)

theorem sector_gram (b : Bool) (x y : L) :
    (∑ s ∈ sector b, W s (encode x) * W s (encode y)) = if x = y then 32 else 0 := by
  simp only [← W_mix]
  have h := half_moment b (mix (encode x) (encode y))
  simp only [ite_eq_right (no_complements x y), mix_eq_zero, encode_injective.eq_iff] at h
  by_cases hxy : x = y <;> simp only [hxy, ↓reduceIte] at h ⊢ <;> linarith

/-- The projective inverse using just one parity of the original Walsh measurements. -/
def recover (b : Bool) (z : H → ℝ) (i : H) : ℝ :=
  2 * ∑ s ∈ sector b, W s i * z s

theorem fold (y : H → ℝ) (b : Bool) (i : H) :
    recover b (baguaAverage y) i = y i + sign b * y (mix 63 i) := by
  have inv (j : H) : (∑ s, W s j * baguaAverage y s) = y j := by
    have h (s : H) : baguaAverage y s = moment y s / 64 := by
      simp only [baguaAverage, moment, W_symm s, W]
    simp_rw [h, ← mul_div_assoc, W_symm _ j]
    rw [← sum_div, inversion]
    ring
  rw [recover, half_sum b (fun s => W s i * baguaAverage y s), inv]
  have p := inv (mix 63 i)
  simp only [W_mix] at p
  simp only [← mul_assoc]
  rw [p]

end AegisOmega.Transfer
