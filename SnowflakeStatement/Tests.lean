/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Erasures

@[expose] public section
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Finset Filter

namespace AegisOmega.Transfer
open Matrix Finset Filter CleanRH.AbjadDoubling CleanRH.BaguaH64V1
open AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder Kronecker

/- AegisTransfer.Patterns.Calibrations -/
open Contrast
def PersistentPair (M : Finset H) :=
  ∃ ρ σ : Matrix (L × Unit) (L × Unit) ℂ,
    ρ.PosSemidef ∧ σ.PosSemidef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧ ρ ≠ σ ∧
      ∀ c : ℝ, reading true M ρ c = reading true M σ c

def RawTest (M : Finset H) (S : Finset ℝ) :=
  ∀ ρ σ : Matrix (L × Unit) (L × Unit) ℂ, ρ.PosSemidef → σ.PosSemidef →
    ρ.trace = 1 → σ.trace = 1 → (∀ c ∈ S, reading true M ρ c = reading true M σ c) → ρ = σ

def ConditionalTest (M : Finset H) (S : Finset ℝ) :=
  ∀ ρ σ : Matrix (L × Unit) (L × Unit) ℂ, ρ.PosSemidef → σ.PosSemidef →
    ρ.trace = 1 → σ.trace = 1 →
      (∀ c ∈ S, normalized (reading true M ρ c) = normalized (reading true M σ c)) → ρ = σ

/- AegisTransfer.Patterns.Recovery -/
def Regular (M : Finset H) (c : ℝ) : Prop :=
  Function.Injective (fun ρ : Matrix (L × Unit) (L × Unit) ℂ => reading true M ρ c)

end AegisOmega.Transfer
