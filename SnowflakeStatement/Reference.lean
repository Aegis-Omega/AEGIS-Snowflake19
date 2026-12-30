/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Binary

@[expose] public section
noncomputable section
open Matrix Finset
open scoped ComplexOrder

namespace AegisOmega.Transfer.Resonance
open AegisOmega.Transfer.Contrast

def sampled (i : L) : H := ([0,18,27,23,30,2,11,37,44,53,60,32,41,49,56,5,12,38,47] : List H).getD i.val 0

def lost : Finset H := univ \ {0,2,5,11,12,16,18,23,27,30,32,37,38,41,44,47,49,53,56,60}

end AegisOmega.Transfer.Resonance

namespace AegisOmega.Transfer.Resonance.RankFive
open AegisOmega.Transfer.Contrast

abbrev Joint.{u_2} (D : Type u_2) := Matrix (L × D) (L × D) ℂ

end AegisOmega.Transfer.Resonance.RankFive

namespace AegisOmega.Transfer.Profiles
open AegisOmega.Transfer.Contrast

def assemble (P : Finset H) (w : H → H → ℂ) (a : H → ℂ) (s t : H) :=
  ∑ i ∈ P, a i * w i s * star (w i t)

end AegisOmega.Transfer.Profiles
