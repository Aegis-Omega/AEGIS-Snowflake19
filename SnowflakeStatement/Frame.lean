/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Geometry

@[expose] public section
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Finset Filter

namespace AegisOmega.Transfer
open Matrix Finset Filter CleanRH.AbjadDoubling CleanRH.BaguaH64V1
open AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder Kronecker

/- AegisTransfer.Coherent -/
section
variable {D : Type*} [Fintype D] [DecidableEq D]
def coef (e : L → H) (M : Finset H) (s : H) (x : L) : ℝ :=
  if s ∈ M then 0 else W s (e x) / 8

def frame (e : L → H) (M : Finset H) : Matrix H L ℂ :=
  Matrix.of fun s x => (coef e M s x : ℂ)

def view (M : Finset H) (v : L → ℂ) (s : H) : ℂ :=
  ∑ x, (coef thin M s x : ℂ) * v x

def encodeJoint (e : L → H) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) :=
  liftOp (extendBy (frame e M) D) ρ

end

/- AegisTransfer.Condition -/
def normalized {I : Type*} [Fintype I] (A : Matrix I I ℂ) := A.trace⁻¹ • A

end AegisOmega.Transfer
