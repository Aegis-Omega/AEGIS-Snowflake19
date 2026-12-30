/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Signals

@[expose] public section
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Finset Filter

namespace AegisOmega.Transfer
open Matrix Finset Filter CleanRH.AbjadDoubling CleanRH.BaguaH64V1
open AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder Kronecker

/- AegisTransfer.Channels -/
section
variable {D : Type*} [Fintype D] [DecidableEq D]
def receive (b : Bool) (M : Finset H) (c : ℝ) (Y : Matrix (H × D) (H × D) ℂ) :=
  cut M (if b then secondLift c ((c:ℂ)^3) Y else evolve c Y 6)

def Identifies (b : Bool) (M : Finset H) (c : ℝ)
    (Y : Matrix (H × D) (H × D) ℂ) (ρ : Matrix (L × D) (L × D) ℂ) :=
  0 < Y.trace ∧ Y.trace ≤ 1 ∧ (normalized Y).PosSemidef ∧ (normalized Y).trace = 1 ∧
  ∀ σ : Matrix (L × D) (L × D) ℂ, σ.trace = 1 →
    normalized (receive b M c (encodeJoint thin ∅ σ)) = normalized Y → σ = ρ

end

end AegisOmega.Transfer
