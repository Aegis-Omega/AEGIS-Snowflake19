/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Mixed

@[expose] public section
noncomputable section
open Matrix Finset
open scoped ComplexOrder

namespace AegisOmega.Transfer.RankScreen
open AegisOmega.Transfer.Contrast
open AegisOmega.Transfer.PhysicalCriterion AegisOmega.Transfer.Resonance.RankFive

def withRef.{u_2} (D : Type u_2) [Fintype D] [DecidableEq D] (M : Finset H) (c : ℝ) (r k : ℕ) :=
  ∀ X Y : Joint D, X.PosSemidef → Y.PosSemidef → X.trace = 1 → Y.trace = 1 →
    min X.rank 19 ≤ r → min Y.rank 19 ≤ k →
    normalized (reading true M X c) = normalized (reading true M Y c) → X = Y

end AegisOmega.Transfer.RankScreen
