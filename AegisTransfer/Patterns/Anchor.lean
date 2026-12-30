/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Normalized

/-! At contrast zero the unreferenced second lift depends only on the trace.
The zero sample is free, even when zero is not among the chosen contrasts. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 420000
set_option maxRecDepth 22000

namespace Contrast
open Matrix
open scoped ComplexOrder

theorem uniform_zero (ρ : Matrix (L × Unit) (L × Unit) ℂ) (s : H) :
    evolve 0 (encodeJoint thin ∅ ρ) 6 (s,()) (s,()) = ρ.trace / 64 := by
  have he (x : L) : damp thin 0 6 ρ (x,()) (x,()) = ρ (x,()) (x,()) := by
    rw [damp_entry,gapBits,mix_same,show weight 0 = 0 by decide,pow_zero,one_mul]
  rw [evolve_formula _ _ _ _ le_rfl,frame_formula]
  have ht : ρ.trace = ∑ x, ρ (x,()) (x,()) := by simp [Matrix.trace,Fintype.sum_prod_type]
  rw [ht,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · rw [he]
    rcases sign_cases s (thin x) with h|h <;> simp [h]
  · intro y _ h
    rw [dead_mode h.symm,mul_zero,zero_div]

theorem same_zero (M : Finset H) {ρ σ : Matrix (L × Unit) (L × Unit) ℂ} (ht : ρ.trace = σ.trace) :
    reading true M ρ 0 = reading true M σ 0 := by
  ext ⟨s,⟨⟩⟩ ⟨t,⟨⟩⟩ : 1
  by_cases h : s = t
  · subst t
    simp [reading,receive,cut,secondLift,uniform_zero,ht]
  · simp [reading,receive,cut,secondLift,h]

theorem extra {n : ℕ} {S : Finset ℝ} (hs : n ≤ S.card) (hp : ∀ c ∈ S, 0 < c) :
    n+1 ≤ (insert 0 S).card := by
  rw [card_insert_of_notMem (fun h => lt_irrefl _ (hp 0 h))]
  omega

theorem raw_four {M : Finset H} (hm : Separates M)
    {ρ σ : Matrix (L × Unit) (L × Unit) ℂ} (ht : ρ.trace = σ.trace)
    {S : Finset ℝ} (hs : 4 ≤ S.card) (hp : ∀ c ∈ S, 0 < c)
    (he : ∀ c ∈ S, reading true M ρ c = reading true M σ c) : ρ = σ := by
  refine raw_five hm true (extra hs hp) ?_
  intro c hc
  rcases mem_insert.mp hc with e|e
  · rw [e,same_zero M ht]
  · exact he c e

theorem cross_eight {M : Finset H} (hm : Separates M)
    {ρ σ : Matrix (L × Unit) (L × Unit) ℂ} (ht : ρ.trace = 1) (hu : σ.trace = 1)
    {S : Finset ℝ} (hs : 8 ≤ S.card) (hp : ∀ c ∈ S, 0 < c)
    (hn : (reading true M ρ 1).trace ≠ 0)
    (he : ∀ c ∈ S, ∀ a d, (reading true M σ c).trace * reading true M ρ c a d =
        (reading true M ρ c).trace * reading true M σ c a d) : ρ = σ := by
  refine cross_nine hm ht hu true (extra hs hp) hn ?_
  intro c hc a d
  rcases mem_insert.mp hc with e|e
  · rw [e,same_zero M (ht.trans hu.symm)]
  · exact he c e a d

end Contrast
end AegisOmega.Transfer
