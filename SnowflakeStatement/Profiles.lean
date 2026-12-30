/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Tests

@[expose] public section
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Finset Filter

namespace AegisOmega.Transfer
open Matrix Finset Filter CleanRH.AbjadDoubling CleanRH.BaguaH64V1
open AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder Kronecker

/- AegisTransfer.Walk and AegisTransfer.Patterns.Profiles -/
def walk (c : ℝ) : ℕ → Mixer
  | 0 => fun z => z
  | k+1 => fun z s =>
      (((1+c)/2:ℝ):ℂ) * walk c k z s +
      (((1-c)/2:ℝ):ℂ) * walk c k z (mix (unitBit k) s)

def ProfileFrame (M P : Finset H) (w : H → H → ℂ) :=
  (∀ i, i ∈ P ↔ ∃ z, lone M i z) ∧
  (∀ i ∈ P, lone M i (w i) ∧ w i i = 1)

def Resolves (M P : Finset H) (w : H → H → ℂ) (T : Mixer) :=
  ∀ a : H → ℂ, (∀ u ∉ M, T (fun t => ∑ i ∈ P, a i * w i t * star (w i t)) u = 0) →
    ∀ i ∈ P, a i = 0

end AegisOmega.Transfer
