/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Resonance

/-! The retained rows recover all scalar signals. Their physical diagonal dynamics
nevertheless annihilate a real symmetric, trace-zero block. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 420000
set_option maxRecDepth 22000

namespace Resonance
open Matrix Contrast
open scoped ComplexOrder

theorem sign_cast (s : H) (x : L) : (signAt s x : ℂ) = (W s (thin x) : ℂ) := by
  rw [signAt,← Complex.ofReal_intCast,wint_real]

theorem separates : Separates lost := by
  rintro _ ⟨v,rfl⟩ h
  have hz (i : L) : (8:ℂ) * v i = 0 := by
    calc
      _ = ∑ j, (if i = j then (8:ℂ) else 0) * v j := by simp
      _ = ∑ j, (∑ k, (back i k : ℂ) * (W (sampled k) (thin j) : ℂ)) * v j := by
        refine sum_congr rfl fun j _ => ?_
        have u := congrArg (fun m : ℤ => (m:ℂ)) (undo_int i j)
        simp only [Int.cast_sum,Int.cast_mul,sign_cast,Int.cast_ite,Int.cast_ofNat,
          Int.cast_zero] at u
        rw [u]
      _ = ∑ k, (back i k : ℂ) * wave v (sampled k) := by
        simp only [sum_mul,wave,mul_sum,mul_assoc]
        rw [sum_comm]
      _ = 0 := sum_eq_zero fun k _ => by rw [h _ (sizes.2.1 k),mul_zero]
  have hv (i : L) : v i = 0 := (mul_eq_zero.mp (hz i)).resolve_left (by norm_num)
  simp [wave,hv]

def G : Matrix L L ℂ := Matrix.of fun i j => (diff i j : ℂ)

theorem hermitian : Gᴴ = G := by
  ext i j : 1
  simp [G,sizes.2.2.2.1 j i]

theorem traceless : G.trace = 0 := by
  simp [G,Matrix.trace,← Int.cast_sum,sizes.2.2.2.2]

theorem nonzero : G ≠ 0 := by
  intro h
  have := congrArg (fun Y : Matrix L L ℂ => Y 0 5) h
  norm_num [G,sizes.2.2.1] at this

theorem entry_zero {s t : H} (hs : s ∉ lost) (ht : t ∉ lost) (h : s ≠ t) :
    encodeJoint thin ∅ (solo G) (s,()) (t,()) = 0 := by
  have h0 := congrArg (fun m : ℤ => (m:ℂ)) (unshifted s hs t ht h)
  simp only [plain,Int.cast_sum,Int.cast_mul,sign_cast,Int.cast_zero,Finset.mul_sum,
    ← mul_assoc] at h0
  rw [frame_formula]
  simp only [G,solo,submatrix_apply,of_apply,← Finset.sum_div,h0,zero_div]

theorem scale (x y : L) :
    ((↑((1:ℝ)/3):ℂ))^gapBits thin x y = (3:ℂ)^(4-gapBits thin x y)/81 := by
  push_cast
  rw [one_div,inv_pow,eq_div_iff (by norm_num : (81:ℂ) ≠ 0)]
  have h : (81:ℂ) = 3^gapBits thin x y * 3^(4-gapBits thin x y) := by
    rw [← pow_add,Nat.add_sub_of_le (diameter_four x y)]
    norm_num
  rw [h,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem diag_zero {s : H} (hs : s ∉ lost) :
    evolve (1/3) (encodeJoint thin ∅ (solo G)) 6 (s,()) (s,()) = 0 := by
  have h0 := congrArg (fun m : ℤ => (m:ℂ)) (shifted s hs)
  simp only [diagonal81,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,sign_cast,
    Int.cast_zero] at h0
  rw [evolve_formula _ _ _ _ le_rfl,frame_formula]
  rw [← zero_div (81*64:ℂ),← h0,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun y _ => ?_
  simp only [damp_entry,scale,G,solo,submatrix_apply,of_apply]
  ring

theorem null : reading true lost (solo G) (1/3) = 0 := by
  ext ⟨s,⟨⟩⟩ ⟨t,⟨⟩⟩ : 1
  by_cases h : s ∈ lost ∨ t ∈ lost
  · simp [reading,receive,cut,h]
  obtain ⟨hs,ht⟩ := not_or.mp h
  by_cases e : s = t
  · subst t
    simpa [reading,receive,cut,hs,secondLift] using diag_zero hs
  · simp [reading,receive,cut,hs,ht,secondLift,e,entry_zero hs ht e]

end Resonance
end AegisOmega.Transfer

