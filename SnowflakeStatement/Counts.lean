/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Reference

@[expose] public section
noncomputable section
open Matrix Finset
open scoped ComplexOrder

namespace AegisOmega.Transfer.RankScreen
open AegisOmega.Transfer.Contrast
open AegisOmega.Transfer.PhysicalCriterion AegisOmega.Transfer.Resonance.RankFive

def pos (P : Finset H) (a : H → ℝ) := P.filter fun i => 0 < a i

def expand (P : Finset H) (w : H → H → ℂ) (a : H → ℝ) :=
  Profiles.assemble P w (fun i => (a i:ℂ))

def screen (M P : Finset H) (w : H → H → ℂ) (c : ℝ) (r k : ℕ) (raw : Bool) :=
  ∀ a : H → ℝ,
    (∀ u ∉ M, walk c 6 (fun t => expand P w a t t) u = 0) →
    (raw = true → (∑ t, expand P w a t t) = 0) →
    (pos P a).card ≤ r → (pos P (-a)).card ≤ k → ∀ i ∈ P, a i = 0

end AegisOmega.Transfer.RankScreen
