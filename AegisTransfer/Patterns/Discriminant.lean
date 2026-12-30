/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Response

/-! An integral Gram determinant tests injectivity of the full linear response.
A single polynomial works simultaneously for every finite reference. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 650000
set_option maxRecDepth 22000

namespace Response
open Matrix Polynomial Contrast
open scoped ComplexOrder

def gram (M : Finset H) : Matrix Col Col ℤ[X] := (pencil M)ᵀ * pencil M
def test (M : Finset H) : ℤ[X] := (gram M).det

theorem real_entries (M : Finset H) (c : ℝ) :
    ((pencil M)ᵀ.map (aeval (c:ℂ))) = (matrix M c)ᴴ := by
  ext ⟨x,y⟩ ⟨s,t⟩ : 1
  rw [conjTranspose_apply,coefficient]
  change matrix M c (s,t) (x,y) = _
  rw [coefficient]
  by_cases h : s = t <;> split <;> simp [h]

theorem gram_eval (M : Finset H) (c : ℝ) :
    (aeval (c:ℂ)) (test M) = ((matrix M c)ᴴ * matrix M c).det := by
  rw [test,AlgHom.map_det]
  change ((gram M).map (aeval (c:ℂ))).det = _
  rw [gram,Matrix.map_mul,real_entries]
  rfl

theorem nonsingular (M : Finset H) (c : ℝ) :
    (aeval (c:ℂ)) (test M) ≠ 0 ↔ Function.Injective (matrix M c).mulVec := by
  rw [gram_eval,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hi x y h
    apply hi
    rw [← mulVec_mulVec,← mulVec_mulVec,h]
  · intro hi x y h
    have he := (Matrix.conjTranspose_mul_self_mulVec_eq_zero (matrix M c) (x-y)).mp
      (by rw [mulVec_sub,h,sub_self])
    exact sub_eq_zero.mp (hi (he.trans (Matrix.mulVec_zero _).symm))

theorem at_full {M : Finset H} (hm : Separates M) :
    (aeval (1:ℂ)) (test M) ≠ 0 := by
  have hi : Function.Injective (fun ρ : Matrix (L × Unit) (L × Unit) ℂ => reading true M ρ 1) := by
    intro ρ σ he
    change reading true M ρ 1 = reading true M σ 1 at he
    rw [at_one true,at_one true] at he
    exact injective_false hm one_ne_zero he
  simpa only [Complex.ofReal_one] using (nonsingular M 1).mpr (to_matrix hi)

theorem rank_at_one (M : Finset H) : (aeval (1:ℂ)) (test M) ≠ 0 ↔ Separates M := by
  refine ⟨?_,at_full⟩
  intro h
  by_contra hn
  obtain ⟨ρ,σ,_,_,_,_,hne,he⟩ := common_obstruction hn
  have hi := (nonsingular M 1).mp (by simpa only [Complex.ofReal_one] using h)
  exact hne (from_matrix hi (he 1))

theorem exact_rank (M : Finset H) (c : ℝ) :
    (aeval (c:ℂ)) (test M) ≠ 0 ↔
      Function.Injective (fun ρ : Matrix (L × Unit) (L × Unit) ℂ => reading true M ρ c) :=
  (nonsingular M c).trans ⟨from_matrix,to_matrix⟩

theorem root_third : (aeval ((1:ℂ)/3)) (test Resonance.lost) = 0 := by
  by_contra hn
  obtain ⟨ρ,σ,_,_,_,_,hne,he⟩ := Resonance.collision
  exact hne ((exact_rank Resonance.lost (1/3)).mp (by push_cast;exact hn) he)

end Response
end AegisOmega.Transfer

