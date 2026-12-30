/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Counts

@[expose] public section
noncomputable section
open Matrix Finset
open scoped ComplexOrder

namespace AegisOmega.Transfer.RankScreen
open AegisOmega.Transfer.Contrast
open AegisOmega.Transfer.PhysicalCriterion AegisOmega.Transfer.Resonance.RankFive

def onStates (M : Finset H) (c : ℝ) (r k : ℕ) (raw : Bool) :=
  ∀ A B : Single, A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    A.rank ≤ r → B.rank ≤ k →
    (if raw then viewAt M c A = viewAt M c B
      else normalized (viewAt M c A) = normalized (viewAt M c B)) → A = B

end AegisOmega.Transfer.RankScreen
