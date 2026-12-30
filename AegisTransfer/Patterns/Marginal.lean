/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Anchor

/-! Recovery of the partial trace restores the missing success probabilities.
This keeps the eight-contrast test valid in the presence of a finite reference. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 490000
set_option maxRecDepth 22000

namespace Contrast
open Matrix
open scoped ComplexOrder

variable {D : Type*} [Fintype D] [DecidableEq D]

def marginal (ρ : Matrix (L × D) (L × D) ℂ) : Matrix (L × Unit) (L × Unit) ℂ :=
  Matrix.of fun a d => ∑ i : D, ρ (a.1,i) (d.1,i)

omit [DecidableEq D] in
theorem trace_marginal (ρ : Matrix (L × D) (L × D) ℂ) : (marginal ρ).trace = ρ.trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,marginal]

theorem read_marginal (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) (s t : H) (c : ℝ) :
    reading true M (marginal ρ) c (s,()) (t,()) =
      ∑ i : D, reading true M ρ c (s,i) (t,i) := by
  by_cases h : s ∈ M ∨ t ∈ M
  · simp [reading,receive,cut,h]
  by_cases st : s = t
  · subst t
    simp only [reading,receive,cut,of_apply,h,↓reduceIte,secondLift,
      evolve_formula _ _ _ 6 le_rfl,frame_formula,damp_entry,marginal,
      Finset.mul_sum,Finset.sum_div]
    rw [sum_comm (s := (univ : Finset D))]
    exact sum_congr rfl fun _ _ => sum_comm
  · simp only [reading,receive,cut,of_apply,h,↓reduceIte,secondLift,st,
      frame_formula,marginal,Finset.mul_sum,Finset.sum_div]
    rw [sum_comm (s := (univ : Finset D))]
    exact sum_congr rfl fun _ _ => sum_comm

theorem trace_read_marginal (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) (c : ℝ) :
    (reading true M (marginal ρ) c).trace = (reading true M ρ c).trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,read_marginal]

theorem normalized_eight {M : Finset H} (hm : Separates M)
    {ρ σ : Matrix (L × D) (L × D) ℂ}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hp' : σ.PosSemidef) (ht' : σ.trace = 1)
    {S : Finset ℝ} (hs : 8 ≤ S.card) (hc : ∀ c ∈ S, 0 < c ∧ c ≤ 1)
    (he : ∀ c ∈ S, normalized (reading true M ρ c) = normalized (reading true M σ c)) :
    ρ = σ := by
  have hcross (c : ℝ) (h : c ∈ S) := projective
    (survives hm true hp ht (hc c h).1 (hc c h).2)
    (survives hm true hp' ht' (hc c h).1 (hc c h).2) (he c h)
  have eq : marginal ρ = marginal σ := by
    apply cross_eight hm ((trace_marginal ρ).trans ht) ((trace_marginal σ).trans ht') hs
      (fun c h => (hc c h).1)
    · rw [trace_read_marginal]
      exact survives hm true hp ht zero_lt_one le_rfl
    rintro c h ⟨s,⟨⟩⟩ ⟨t,⟨⟩⟩
    rw [trace_read_marginal,trace_read_marginal,read_marginal,read_marginal,
      Finset.mul_sum,Finset.mul_sum]
    exact sum_congr rfl fun i _ => hcross c h _ _
  refine raw_five hm true (S:=S) (by omega) ?_
  intro c h
  have et : (reading true M σ c).trace = (reading true M ρ c).trace := by
    rw [← trace_read_marginal,← trace_read_marginal M ρ,eq]
  ext a d : 1
  have e := hcross c h a d
  rw [et] at e
  exact mul_left_cancel₀ (survives hm true hp ht (hc c h).1 (hc c h).2) e

end Contrast
end AegisOmega.Transfer

