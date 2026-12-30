/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Marginal

/-! A single pair survives every change of contrast if the restricted scalar
map fails. The two sampling statements are converses for the second lift. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 350000
set_option maxRecDepth 22000

open Matrix
open Contrast
open scoped ComplexOrder

def PersistentPair (M : Finset H) :=
  ∃ ρ σ : Matrix (L × Unit) (L × Unit) ℂ,
    ρ.PosSemidef ∧ σ.PosSemidef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧ ρ ≠ σ ∧
      ∀ c : ℝ, reading true M ρ c = reading true M σ c

theorem common_obstruction {M : Finset H} (hf : ¬Separates M) : PersistentPair M := by
  obtain ⟨v,⟨x,hx⟩,hv⟩ := real_witness hf
  obtain ⟨j,hj⟩ := (by decide : ∀ x : L, ∃ j : L, x ≠ j) x
  obtain ⟨hp,ht⟩ := pure_state v j
  have h1 := solo_state hp ht
  have h2 := solo_state hp.transpose ((trace_transpose _).trans ht)
  exact ⟨_,_,h1.1,h2.1,h1.2,h2.2,solo_injective.ne (pure_ne hx hj),
    fun c => (passive_failure thin hv j c).symm⟩

theorem persistent_iff (M : Finset H) : PersistentPair M ↔ ¬Separates M := by
  refine ⟨?_,common_obstruction⟩
  rintro ⟨ρ,σ,_,_,_,_,hne,he⟩ hm
  have h := he 1
  rw [at_one true,at_one true] at h
  exact hne (injective_false hm one_ne_zero h)

def RawTest (M : Finset H) (S : Finset ℝ) :=
  ∀ ρ σ : Matrix (L × Unit) (L × Unit) ℂ, ρ.PosSemidef → σ.PosSemidef →
    ρ.trace = 1 → σ.trace = 1 → (∀ c ∈ S, reading true M ρ c = reading true M σ c) → ρ = σ

def ConditionalTest (M : Finset H) (S : Finset ℝ) :=
  ∀ ρ σ : Matrix (L × Unit) (L × Unit) ℂ, ρ.PosSemidef → σ.PosSemidef →
    ρ.trace = 1 → σ.trace = 1 →
      (∀ c ∈ S, normalized (reading true M ρ c) = normalized (reading true M σ c)) → ρ = σ

theorem raw_iff (M : Finset H) {S : Finset ℝ} (hs : 4 ≤ S.card) (hp : ∀ c ∈ S, 0 < c) :
    RawTest M S ↔ Separates M := by
  refine ⟨?_,fun hm _ _ _ _ ht hu => raw_four hm (ht.trans hu.symm) hs hp⟩
  intro h
  by_contra hn
  obtain ⟨ρ,σ,hp,hq,ht,hu,hne,he⟩ := common_obstruction hn
  exact hne (h ρ σ hp hq ht hu fun c _ => he c)

theorem normalized_iff (M : Finset H) {S : Finset ℝ}
    (hs : 8 ≤ S.card) (hc : ∀ c ∈ S, 0 < c ∧ c ≤ 1) :
    ConditionalTest M S ↔ Separates M := by
  refine ⟨?_,fun hm _ _ hp hq ht hu => normalized_eight hm hp ht hq hu hs hc⟩
  intro h
  by_contra hn
  obtain ⟨ρ,σ,hp,hq,ht,hu,hne,he⟩ := common_obstruction hn
  exact hne (h ρ σ hp hq ht hu fun c _ => congrArg normalized (he c))

end AegisOmega.Transfer
