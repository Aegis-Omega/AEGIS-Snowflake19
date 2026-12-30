/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Observation

@[expose] public section
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Finset Filter

namespace AegisOmega.Transfer
open Matrix Finset Filter CleanRH.AbjadDoubling CleanRH.BaguaH64V1
open AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder Kronecker

/- AegisTransfer.Limits -/
def Collision (e : L → H) (b : Bool) (M : Finset H) (c : ℝ) :=
  ∃ ρ σ : Matrix (L × Unit) (L × Unit) ℂ, ρ.PosSemidef ∧ σ.PosSemidef ∧
    ρ.trace = 1 ∧ σ.trace = 1 ∧ ρ ≠ σ ∧
    receive b M c (encodeJoint e ∅ ρ) = receive b M c (encodeJoint e ∅ σ)

/- AegisTransfer.Patterns.Sparse -/
def Separates (M : Finset H) :=
  ∀ z, Word z → (∀ i ∉ M, z i = 0) → ∀ i, z i = 0

/- AegisTransfer.Patterns.Derivatives -/
namespace Stars

def loc (f : H → ℂ) : Finset H := univ.filter fun s => f s ≠ 0

end Stars

/- AegisTransfer.Patterns.RankTwo -/
def UniquePivot (M : Finset H) :=
  ∀ ⦃s t : H⦄ ⦃z w : H → ℂ⦄, lone M s z → lone M t w → s = t

/- AegisTransfer.Patterns.Return -/
def Sees (M : Finset H) (T : Mixer) :=
  ∀ (s : H) (z : H → ℂ), lone M s z → ∃ u ∉ M, T (fun t => z t * star (z t)) u ≠ 0

/- AegisTransfer.Patterns.Four -/
def imbalance (T : Finset L) (u s : H) :=
  ∑ x ∈ T, wint (mix s u) (thin x)

def pattern (T : Finset L) (u : H) := univ.filter fun s => imbalance T u s ≠ 0

def FourLost (M : Finset H) :=
  ∃ T : Finset L, T.card = 4 ∧ ∃ u : H, pattern T u ⊆ M

/- AegisTransfer.Patterns.Spectrum -/
open scoped Classical in

def failures (k : ℕ) : Finset (Finset H) :=
  (powersetCard k univ).filter fun M => ¬Separates M

/- AegisTransfer.Patterns.Pooling -/
def pool (M : Finset H) : Mixer := fun d _ => ∑ s ∈ univ \ M, d s

/- AegisTransfer.Patterns.Contrasts -/
section
variable {D : Type*} [Fintype D] [DecidableEq D]
namespace Contrast

def reading (b : Bool) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) (c : ℝ) :=
  receive b M c (encodeJoint thin ∅ ρ)

end Contrast

end

end AegisOmega.Transfer
