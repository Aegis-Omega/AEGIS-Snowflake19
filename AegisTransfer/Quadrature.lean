/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Condition

/-! Direct prime matrix synthesis. The missing Walsh rows are removed before
any decoding or Gram product. Real and imaginary parts have separate prime
laws in this version so both enjoy the full erasure guarantee. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder
set_option maxHeartbeats 900000

def quad (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

theorem quad_bound (b : Bool) (z : ℂ) (hz : ‖z‖ ≤ 1) : |quad b z| ≤ 1 := by
  cases b
  · exact (Complex.abs_re_le_norm _).trans hz
  · exact (Complex.abs_im_le_norm _).trans hz

def quadrature (M : Finset H) (y : Bool → H → ℝ) (s : H) : ℂ :=
  if s ∈ M then 0 else ((y false s : ℂ) + (y true s : ℂ) * Complex.I) / 8

theorem quadrature_view (M : Finset H) (v : L → ℂ) :
    quadrature M (fun b => band thin (fun x => quad b (v x))) = view M v := by
  funext s
  by_cases hs : s ∈ M
  · simp [quadrature,view,coef,hs]
  simp only [quadrature,hs,↓reduceIte,band,view,coef,quad,Bool.false_eq_true,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    sum_mul, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun x _ => ?_
  conv => rhs; arg 2; rw [← Complex.re_add_im (v x)]
  ring

theorem quadrature_error {M : Finset H} (hm : M.card ≤ 15) (v : L → ℂ)
    (y : Bool → H → ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ b s, |y b s - band thin (fun x => quad b (v x)) s| ≤ δ) (x : L) :
    ‖rebuild M hm (quadrature M y) x - v x‖ ≤ 86 * δ := by
  have hR (s : H) (hs : s ∉ M) : 8 * (quadrature M y s).re = y false s := by
    simp [quadrature,hs]
    ring
  have hI (s : H) (hs : s ∉ M) : 8 * (quadrature M y s).im = y true s := by
    simp [quadrature,hs]
    ring
  have hr := repair_bound hm (v := fun i => (v i).re)
    (z := fun s => 8 * (quadrature M y s).re) (δ := δ)
    (fun s hs => by rw [hR s hs]; exact h false s) x
  have hi := repair_bound hm (v := fun i => (v i).im)
    (z := fun s => 8 * (quadrature M y s).im) (δ := δ)
    (fun s hs => by rw [hI s hs]; exact h true s) x
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [rebuild,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,sub_zero,zero_add,add_zero]
  refine (add_le_add hr hi).trans ?_
  have hf : (fee x : ℝ) ≤ 43 := by unfold fee; split_ifs <;> norm_num
  linarith [mul_le_mul_of_nonneg_right hf hd]

abbrev PairLaws (D : Type*) := Bool → Laws D

def feed {D : Type*} (S : Finset ℕ) (a : PairLaws D) (r : ℕ)
    (p : Pick r) (i : D) (j : L × D) (b : Bool) : H → ℝ := switched S (a b i j) r p

def raw {D : Type*} (S : Finset ℕ) (a : PairLaws D) (r : ℕ)
    (p : Pick r) (M : Finset H) : Matrix (H × D) (L × D) ℂ :=
  Matrix.of fun i j => quadrature M (feed S a r p i.2 j) i.1

def repaired {D : Type*} (S : Finset ℕ) (a : PairLaws D) (r : ℕ)
    (p : Pick r) (M : Finset H) (hm : M.card ≤ 15) : Matrix (L × D) (L × D) ℂ :=
  Matrix.of fun i j => rebuild M hm (fun s => raw S a r p M (s,i.2) j) i.1

theorem calibrate_raw {D : Type*} [Fintype D] [DecidableEq D]
    {S : Finset ℕ} {a : PairLaws D} {r : ℕ} {p : Pick r} (M : Finset H)
    (B : Matrix (L × D) (L × D) ℂ)
    (he : ∀ b i j, switched S (a b i j) r p =
       band thin (fun x => quad b (B (x,i) j))) :
    raw S a r p M = extendBy (frame thin M) D * B := by
  ext ⟨s,i⟩ j : 1
  have h : feed S a r p i j = fun b => band thin (fun x => quad b (B (x,i) j)) :=
    funext fun b => he b i j
  rw [raw,of_apply,h,quadrature_view M (fun x => B (x,i) j)]
  simp [view,Matrix.mul_apply,Fintype.sum_prod_type,extendBy,Matrix.one_apply,
    frame,mul_ite,ite_mul]

end AegisOmega.Transfer
