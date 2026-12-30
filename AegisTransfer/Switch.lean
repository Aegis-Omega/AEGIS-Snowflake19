/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Erasures

/-! One change of Walsh coordinates implements a two-carry readout on the same
orbit. A sign on the six outer vertices is needed for the odd picture. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset AegisOmega.KernelMean.Packet.Dyadic CleanRH.Snowflake19 CleanRH.AbjadDoubling
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

/-- Observe 01 in the first two carries of each three-step block. -/
def two (x : L) : Bool := decide (word 2 (m := 19) ⟨x.val, ZMod.val_lt x⟩ = 1)
def thin (x : L) : H :=
  ⟨collect two 6 x, (by decide : ∀ t : L, collect two 6 t < 64) x⟩

theorem two_carries (x : L) : two x = decide (5 ≤ x.val ∧ x.val ≤ 9) := by
  rw [two,word_eq_div]
  change decide (4 * x.val / 19 = 1) = _
  simp only [decide_eq_decide]; omega

theorem thin_rotates : ∀ x : L, thin (8*x) = roll (thin x) := by decide

theorem thin_injective : Function.Injective thin := by
  change ∀ ⦃x y : L⦄, thin x = thin y → x = y
  decide

/-- The exceptional orbit is exactly the six rotations of twice the first basis vector. -/
def rim (x : L) : Bool := decide (x^6 = 7)
theorem rim_iff : ∀ x : L, rim x = true ↔ ∃ i : Fin 6, x = 2 * 8^i.val := by decide

def relabel : Equiv.Perm L where
  toFun x := if rim x then -(2*x) else 2*x
  invFun x := if rim (10*x) then -(10*x) else 10*x
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide

theorem relabel_rotates : ∀ x : L, relabel (8*x) = 8 * relabel x := by decide

/-- Circulant map R + R³ + R⁴ over F₂. Its transpose is R² + R³ + R⁵. -/
def wire (i : H) := mix (roll i) (mix (roll^[3] i) (roll^[4] i))
def wireT (i : H) := mix (roll^[2] i) (mix (roll^[3] i) (roll^[5] i))

theorem wire_order : ∀ i, wire (wire i) = i ∧ wireT (wireT i) = i ∧
    wireT (roll i) = roll (wireT i) ∧ parity (wireT i) = parity i := by decide

def switchMask : Equiv.Perm H where
  toFun := wireT
  invFun := wireT
  left_inv x := (wire_order x).2.1
  right_inv x := (wire_order x).2.1

theorem transpose_rule (s i : H) : W (wireT s) i = W s (wire i) := by
  have h : ∀ s i : H, CleanRH.BaguaH64V1.odd i.val (wireT s).val =
      CleanRH.BaguaH64V1.odd (wire i).val s.val := by decide
  simp only [W,baguaValue,h]

theorem switch_rule : ∀ x : L,
    thin (relabel x) = if rim x then mix 63 (wire (encode x)) else wire (encode x) := by decide

def phase (b : Bool) (x : L) : ℝ := if rim x then sign b else 1

theorem transfer_sign (s : H) (x : L) :
    W s (thin (relabel x)) = phase (parity s) x * W (wireT s) (encode x) := by
  rw [switch_rule,phase,transpose_rule]
  split
  · rw [W_mix,parity_sign]
  · rw [one_mul]

/-- Link the two pictures before computing one common prime law. -/
def linked (v : L → ℝ) : Pictures := fun b p =>
  phase b (encoding p) * v (relabel (encoding p))

theorem linked_fits {v : L → ℝ} {B : ℝ} (h : ∀ i, |v i| ≤ B) : Diamond (linked v) B := by
  intro p
  have h1 (b : Bool) (x : L) : |phase b x| = 1 := by
    cases b <;> unfold phase <;> split <;> norm_num [sign]
  simp only [linked, abs_mul, h1, one_mul, two_mul]
  exact add_le_add (h _) (h _)

/-- No second choice of weights is made when switching representations. -/
theorem switch_exact (v : L → ℝ) (s : H) :
    64 * baguaAverage (pack (linked v)) (wireT s) = band thin v s := by
  rw [pack_walsh, (wire_order s).2.2.2, mul_div_cancel₀ _ (by norm_num : (64:ℝ) ≠ 0)]
  rw [band, ← Equiv.sum_comp relabel (fun i => W s (thin i) * v i)]
  refine sum_congr rfl fun x _ => ?_
  rw [linked,encoding.apply_symm_apply,transfer_sign]
  ring

/-- A false sign gives a concrete error of size 2 on an outer vertex. -/
theorem rim_matters :
    W 1 (thin (relabel 2)) - W (wireT 1) (encode 2) = -2 ∨
    W 1 (thin (relabel 2)) - W (wireT 1) (encode 2) = 2 := by
  simp only [← wint_real]
  exact_mod_cast (by decide :
    wint 1 (thin (relabel 2)) - wint (wireT 1) (encode 2) = -2 ∨
    wint 1 (thin (relabel 2)) - wint (wireT 1) (encode 2) = 2)

end AegisOmega.Transfer
