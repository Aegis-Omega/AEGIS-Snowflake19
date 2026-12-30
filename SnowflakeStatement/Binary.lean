/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Raw

@[expose] public section
noncomputable section
open Matrix Finset
open scoped ComplexOrder

namespace AegisOmega.Transfer.PhysicalCriterion
open AegisOmega.Transfer.Contrast

abbrev Tagged := Matrix (L × Bool) (L × Bool) ℂ

def rawBit (M : Finset H) (c : ℝ) :=
  ∀ A B : Tagged, A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    reading true M A c = reading true M B c → A = B

def traced (M P : Finset H) (w : H → H → ℂ) (T : Mixer) :=
  ∀ a : H → ℂ,
    (∀ u ∉ M, T (fun t => ∑ i ∈ P, a i * w i t * star (w i t)) u = 0) →
    (∑ i ∈ P, a i * (∑ t, w i t * star (w i t))) = 0 →
    ∀ i ∈ P, a i = 0

end AegisOmega.Transfer.PhysicalCriterion
