/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Hadamard

/-! A congruence at 1 for rational roots, followed by a mask-independent
sufficient condition for coherent recovery after the second lift. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 650000
set_option maxRecDepth 22000

namespace Response
open Polynomial

theorem clear_at_one {a b d : ℕ} {c : ℝ} (hc : (b:ℝ) * c = a)
    (hd : (d:ℤ) ∣ (a:ℤ)-b) (P : ℤ[X]) :
    ∃ k : ℕ, ∃ u : ℤ,
      (b:ℝ)^k * (aeval c P - (↑(P.eval 1):ℝ)) = (d:ℝ) * u := by
  obtain ⟨w,hw⟩ := hd
  have hcast : (a:ℝ)-b = (d:ℝ) * w := by exact_mod_cast hw
  induction P using Polynomial.induction_on with
  | C z =>
    refine ⟨0,0,?_⟩
    simp
  | add P Q hp hq =>
    obtain ⟨k,u,hu⟩ := hp
    obtain ⟨l,v,hv⟩ := hq
    refine ⟨k+l,(b:ℤ)^l*u + (b:ℤ)^k*v,?_⟩
    rw [map_add,eval_add,pow_add]
    push_cast
    linear_combination (b:ℝ)^l * hu + (b:ℝ)^k * hv
  | monomial n z h =>
    obtain ⟨k,u,hu⟩ := h
    let Q : ℤ[X] := C z * X ^ n
    change (b:ℝ)^k * (aeval c Q - (↑(Q.eval 1):ℝ)) = (d:ℝ) * u at hu
    refine ⟨k+1,(a:ℤ)*u + (b:ℤ)^k*w*Q.eval 1,?_⟩
    rw [pow_succ (X : ℤ[X]) n,← mul_assoc (C z)]
    change (b:ℝ)^(k+1) * (aeval c (Q * X) - (↑(eval 1 (Q * X) : ℤ):ℝ)) = _
    rw [map_mul,aeval_X,eval_mul,eval_X,mul_one,pow_succ]
    push_cast
    linear_combination (a:ℝ) * hu + (b:ℝ)^k * (aeval c Q) * hc +
      (b:ℝ)^k * (↑(Q.eval 1):ℝ) * hcast

theorem divides_at_one {a b d : ℕ} {c : ℝ} (hc : (b:ℝ) * c = a)
    (hd : (d:ℤ) ∣ (a:ℤ)-b) (hb : Nat.Coprime d b) {P : ℤ[X]}
    (h : aeval (c:ℂ) P = 0) : d ∣ (P.eval 1).natAbs := by
  have h0 := (real_root P c).mp h
  rw [eval_map,← aeval_def] at h0
  obtain ⟨k,u,hu⟩ := clear_at_one hc hd P
  rw [h0] at hu
  have hu' : (b:ℤ)^k * P.eval 1 = (d:ℤ) * (-u) := by
    have he : (b:ℝ)^k * (↑(P.eval 1):ℝ) = (d:ℝ) * (-u:ℤ) := by
      push_cast
      linear_combination -hu
    exact_mod_cast he
  have hdv := Int.natCast_dvd.mp (show (d:ℤ) ∣ (b:ℤ)^k * P.eval 1 from ⟨-u,hu'⟩)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hdv
  exact (hb.pow_right k).dvd_of_dvd_mul_left hdv

theorem safe {M : Finset H} (hm : Separates M)
    {a b d : ℕ} {c : ℝ} (hc : (b:ℝ) * c = a) (hc0 : c ≠ 0)
    (hd : (d:ℤ) ∣ (a:ℤ)-b) (hb : Nat.Coprime d b)
    (hodd : Nat.Coprime d 2) (hsq : Squarefree d) (hbig : 1309 < d) :
    (aeval (c:ℂ)) (test M) ≠ 0 := by
  obtain ⟨v,hv,hi,hn⟩ := selected hm
  apply good_minor hv hi hc0
  intro h
  have hdiv := divides_at_one hc hd hb h
  rw [at_one_int,Int.natAbs_pow,hsq.dvd_pow_iff_dvd (by decide : 38 ≠ 0),exact_factor,
    Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by decide] at hdiv
  have hq := (hodd.pow_right 30).dvd_of_dvd_mul_left hdiv
  have hz : (zeroOne v).det ≠ 0 := fun e => hn (by rw [exact_factor,e,mul_zero])
  exact (not_le.mpr hbig) ((Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hq).trans (short_det v))

theorem dyadic {M : Finset H} (hm : Separates M) :
    (aeval (↑((683:ℝ)/2048):ℂ)) (test M) ≠ 0 := by
  apply safe (a:=683) (b:=2048) (d:=1365) hm
  · norm_num
  · norm_num
  · decide
  · decide
  · decide
  · rw [show 1365 = 3 * (5 * (7 * 13)) from rfl, Nat.squarefree_mul (by decide),
      Nat.squarefree_mul (show Nat.Coprime 5 (7*13) by decide),
      Nat.squarefree_mul (show Nat.Coprime 7 13 by decide)]
    exact ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 5).squarefree,
      (by decide : Nat.Prime 7).squarefree,(by decide : Nat.Prime 13).squarefree⟩
  · decide

end Response
end AegisOmega.Transfer

