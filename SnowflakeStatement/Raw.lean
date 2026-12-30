/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Profiles

@[expose] public section
noncomputable section
open Matrix Finset
open scoped ComplexOrder

namespace AegisOmega.Transfer.PhysicalCriterion
open AegisOmega.Transfer.Contrast

abbrev Single := Matrix (L × Unit) (L × Unit) ℂ

abbrev viewAt (M : Finset H) (c : ℝ) (A : Single) := reading true M A c

def conditioned (M : Finset H) (c : ℝ) :=
  ∀ A B : Single, A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    normalized (reading true M A c) = normalized (reading true M B c) → A = B

end AegisOmega.Transfer.PhysicalCriterion
