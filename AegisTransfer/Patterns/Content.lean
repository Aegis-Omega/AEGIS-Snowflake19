/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Exceptions

/-! Divisibility comes from the actual downward-closed set of Walsh labels.
A subset sum replaces each column by a multiple of 2 to its Hamming weight. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

namespace Response
open Matrix

def incidence : Matrix L L ℤ := Matrix.of fun i j =>
  if ((thin i).val &&& (thin j).val) = (thin i).val then 1 else 0

theorem triangular : incidence.det = 1 := by
  have h : ∀ i j : L, thin j < thin i → incidence i j = 0 := by
    intro i j e
    apply ite_eq_right
    intro h
    have k : (thin i).val &&& (thin j).val ≤ (thin j).val := Nat.and_le_right
    rw [h] at k
    exact Nat.not_le_of_lt e k
  let _ : LinearOrder L := LinearOrder.lift' thin thin_injective
  have hu : incidence.IsUpperTriangular := by
    exact fun {i j} hij => h i j hij
  rw [det_of_isUpperTriangular hu]
  exact prod_eq_one fun i _ => (by decide : ∀ j : L, incidence j j = 1) i

def hit (s : H) (j : L) : ℤ :=
  if s.val &&& (thin j).val = 0 then 1 else 0

theorem column_identity : ∀ (s : H) (j : L),
    (∑ i, wint s (thin i) * incidence i j) = (2:ℤ)^weight (thin j) * hit s j := by
  intro s
  fin_cases s <;> as_aux_lemma => decide

theorem size_product : ∏ j : L, (2:ℤ) ^ weight (thin j) = 2^30 := by decide

def zeroOne (v : L → H) : Matrix L L ℤ := Matrix.of fun i j => hit (v i) j

theorem exact_factor (v : L → H) : (signs v).det = 2^30 * (zeroOne v).det := by
  have h : signs v * incidence =
      Matrix.of (fun i j => (2:ℤ)^weight (thin j) * zeroOne v i j) := by
    ext i j : 1
    exact column_identity (v i) j
  have d := congrArg Matrix.det h
  rw [det_mul,triangular,mul_one,det_mul_row,size_product] at d
  exact d

end Response
end AegisOmega.Transfer

