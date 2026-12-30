/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Walsh

/-! Two integer witnesses for exact uncertainty and erasure estimates.
The finite checks use only the kernel's reduction of `decide`. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open CleanRH.BaguaH64V1 Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- The two rows are normalized to have absolute value at most three. -/
def dual (splitMode : Bool) (t : H) : ℤ :=
  if splitMode then ([
    3, 0, 0, 0, 0, -1, 0, 0, 0, -3, -1, 0, 0, 0, 0, 2,
    0, -1, -3, 0, -1, 0, 0, 3, 0, 0, 0, -3, 0, 3, 2, 0,
    0, 0, -1, 0, -3, 0, 0, 2, -1, 0, 0, 3, 0, -3, 3, 0,
    0, 0, 0, 2, 0, 3, -3, 0, 0, 2, 3, 0, 2, 0, 0, 3] : List ℤ).getD t.val 0
  else ([
    3, -3, -3, 2, -3, -3, 2, 3, -3, -3, -3, 0, 2, 3, 3, 3,
    -3, -3, -3, 3, -3, -3, 0, 2, 2, 0, 3, -3, 3, 2, 3, 0,
    -3, 2, -3, 3, -3, 0, 3, 3, -3, 3, -3, 2, 0, -3, 2, 0,
    2, 3, 0, 3, 3, 2, -3, 0, 3, 3, 2, 0, 3, 0, 0, 3] : List ℤ).getD t.val 0

def distance (splitMode : Bool) : ℕ := if splitMode then 4 else 8

def wint (s i : H) : ℤ := if odd i.val s.val then -1 else 1

theorem wint_real (s i : H) : (wint s i : ℝ) = W s i := by
  unfold wint W AegisOmega.KernelMean.Packet.Dyadic.baguaValue
  split <;> norm_num

theorem certificate_norm : ∀ b : Bool, ∀ t : H,
    -3 ≤ dual b t ∧ dual b t ≤ 3 ∧ dual b (roll t) = dual b t := by decide

theorem certificate_support : ∀ t : H, parity t = true → dual true t = 0 := by decide

theorem certificate : ∀ b : Bool, ∀ x : L,
    ∑ t : H, dual b t * wint t (encode x) = 3 * (distance b:ℤ) := by decide

/-- The nonzero input is supported on an affine 3-flat in the six-bit space. -/
def flat : Finset L := {2,3,4,9,10,15,16,17}

def visible : Finset H := {0,7,18,21,42,45,56,63}

theorem flat_certificate : ∀ s : H,
    ((∑ x ∈ flat, wint s (encode x)) ≠ 0 ↔ s ∈ visible) := by decide

theorem flat_sizes :
    flat.card = 8 ∧ visible.card = 8 ∧
    (visible ∩ sector false).card = 4 ∧ (visible ∩ sector true).card = 4 := by decide

end AegisOmega.Transfer
