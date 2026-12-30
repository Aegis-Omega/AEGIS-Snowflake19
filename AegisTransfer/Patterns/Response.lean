/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Physical

/-! The same integral polynomial matrix acts on every reference block.
The row scaling by 64 removes both Walsh normalization factors. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 590000
set_option maxRecDepth 22000

namespace Response
open Matrix Polynomial Contrast
open scoped ComplexOrder

abbrev Row := H × H
abbrev Col := L × L
def order (s : Row) (x : Col) : ℕ := if s.1 = s.2 then gapBits thin x.1 x.2 else 3

def pencil (M : Finset H) : Matrix Row Col ℤ[X] :=
  Matrix.of fun s x => if s.1 ∈ M ∨ s.2 ∈ M then 0 else
    C (wint s.1 (thin x.1) * wint s.2 (thin x.2)) * X ^ order s x

def matrix (M : Finset H) (c : ℝ) : Matrix Row Col ℂ :=
  (pencil M).map (aeval (c:ℂ))

theorem coefficient (M : Finset H) (c : ℝ) (s t : H) (x y : L) :
    matrix M c (s,t) (x,y) = if s ∈ M ∨ t ∈ M then 0 else
      (W s (thin x):ℂ) * (W t (thin y):ℂ) * (c:ℂ) ^ (if s = t then gapBits thin x y else 3) := by
  simp [matrix,pencil,order,apply_ite (aeval (R:=ℤ) (c:ℂ)),← wint_real]

variable {D : Type*} [Fintype D] [DecidableEq D]
def slice (ρ : Matrix (L × D) (L × D) ℂ) (i j : D) : Col → ℂ := fun x => ρ (x.1,i) (x.2,j)

theorem response (M : Finset H) (c : ℝ) (ρ : Matrix (L × D) (L × D) ℂ)
    (i j : D) (s t : H) :
    (matrix M c *ᵥ slice ρ i j) (s,t) = 64 * reading true M ρ c (s,i) (t,j) := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,coefficient,slice,reading,receive,
    cut,of_apply,secondLift,↓reduceIte]
  by_cases h : s ∈ M ∨ t ∈ M
  · simp [h]
  simp only [h,↓reduceIte]
  split
  · rw [evolve_formula _ _ _ _ le_rfl,frame_formula]
    simp only [Finset.mul_sum,damp_entry]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  · rw [frame_formula]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring

theorem from_matrix {M : Finset H} {c : ℝ}
    (hi : Function.Injective (matrix M c).mulVec) :
    Function.Injective (fun ρ : Matrix (L × D) (L × D) ℂ => reading true M ρ c) := by
  intro ρ σ he
  change reading true M ρ c = reading true M σ c at he
  ext ⟨x,i⟩ ⟨y,j⟩ : 1
  have eq : slice ρ i j = slice σ i j := by
    apply hi
    funext ⟨s,t⟩
    rw [response,response,he]
  exact congrFun eq (x,y)

theorem to_matrix {M : Finset H} {c : ℝ}
    (hi : Function.Injective (fun ρ : Matrix (L × Unit) (L × Unit) ℂ => reading true M ρ c)) :
    Function.Injective (matrix M c).mulVec := by
  intro a b he
  let u (f : Col → ℂ) : Matrix (L × Unit) (L × Unit) ℂ :=
    Matrix.of fun p q => f (p.1,q.1)
  have eq : u a = u b := by
    apply hi
    ext ⟨s,⟨⟩⟩ ⟨t,⟨⟩⟩ : 1
    apply mul_left_cancel₀ (by norm_num : (64:ℂ) ≠ 0)
    rw [← response,← response]
    exact congrFun he (s,t)
  funext ⟨x,y⟩
  exact congrArg (fun X : Matrix (L × Unit) (L × Unit) ℂ => X (x,()) (y,())) eq

end Response
end AegisOmega.Transfer

