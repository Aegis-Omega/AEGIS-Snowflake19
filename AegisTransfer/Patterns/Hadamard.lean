/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Content

/-! A Hadamard bound via the arithmetic and geometric means of the Gram eigenvalues.
The determinant left after removing the subset factors is small. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 640000
set_option maxRecDepth 22000

namespace Response
open Matrix

theorem hadamard (v : L → H) : (signs v).det ^ 2 ≤ (19:ℤ)^19 := by
  let A := (signs v).map (algebraMap ℤ ℝ)
  have card : Fintype.card L = 19 := by decide
  have tr : (A * Aᴴ).trace = (361:ℝ) := by
    have h (i j : L) : A i j * star (A i j) = 1 := by
      rcases wint_cases (v i) (thin j) with h|h <;> simp [A,signs,h]
    change (∑ i : L, ∑ j : L, A i j * star (A i j)) = _
    simp only [h]
    norm_num [card]
  have hp := posSemidef_self_mul_conjTranspose A
  let z := hp.isHermitian.eigenvalues
  have hsum : ∑ i, z i = 361 := by
    rw [hp.isHermitian.trace_eq_sum_eigenvalues] at tr
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using tr
  have hnn (i : L) : 0 ≤ z i := hp.eigenvalues_nonneg i
  have hg := Real.geom_mean_le_arith_mean univ (fun _ : L => 1) z
    (fun _ _ => zero_le_one) (by simp [card]) (fun i _ => hnn i)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Real.rpow_one,one_mul,hsum] at hg
  rw [show (361:ℝ)/(Fintype.card L) = 19 by norm_num [card]] at hg
  have hf := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ => hnn i) _) hg (Fintype.card L)
  rw [Real.rpow_inv_natCast_pow (prod_nonneg fun i _ => hnn i) (by rw [card];decide),card] at hf
  have hd : (A*Aᴴ).det = ∏ i, z i := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using hp.isHermitian.det_eq_prod_eigenvalues
  have ha : A.det = (↑(signs v).det : ℝ) := ((algebraMap ℤ ℝ).map_det (signs v)).symm
  rw [← hd,det_mul,det_conjTranspose,star_trivial,ha,← sq] at hf
  exact_mod_cast hf

theorem short_det (v : L → H) : (zeroOne v).det.natAbs ≤ 1309 := by
  have h := hadamard v
  rw [exact_factor,mul_pow] at h
  by_contra! hn
  have hb : (1310:ℤ) ≤ |(zeroOne v).det| := by rw [← Int.natCast_natAbs];omega
  have he := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 1310) hb 2
  rw [sq_abs] at he
  linarith

end Response
end AegisOmega.Transfer

