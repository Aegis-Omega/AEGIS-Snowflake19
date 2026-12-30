/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Channel

@[expose] public section
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Finset Filter

namespace AegisOmega.Transfer
open Matrix Finset Filter CleanRH.AbjadDoubling CleanRH.BaguaH64V1
open AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder Kronecker

/- AegisTransfer.Words -/
def wave (v : L → ℂ) (s : H) := ∑ x, (W s (thin x) : ℂ) * v x

def Word (z : H → ℂ) := ∃ v, z = wave v

/- AegisTransfer.Support -/
def lone (M : Finset H) (s : H) (z : H → ℂ) :=
  s ∉ M ∧ z s ≠ 0 ∧ Word z ∧ ∀ r ∉ M, r ≠ s → z r = 0

/- AegisTransfer.Blocks -/
def Block (Z : H → H → ℂ) :=
  (∀ t, Word (fun s => Z s t)) ∧ (∀ s, Word (Z s))

def Quiet (M : Finset H) (Z : H → H → ℂ) :=
  ∀ s ∉ M, ∀ t ∉ M, s ≠ t → Z s t = 0

/- AegisTransfer.Criterion -/
abbrev Mixer := (H → ℂ) → H → ℂ

def Detects (M : Finset H) (T : Mixer) :=
  ∀ Z, Block Z → Quiet M Z → (∀ u ∉ M, T (fun t => Z t t) u = 0) → ∀ s t, Z s t = 0

def Homogeneous (T : Mixer) :=
  ∀ (a : ℂ) (z : H → ℂ) (s : H), T (fun t => a * z t) s = a * T z s

/- AegisTransfer.Walk -/
section
variable {D : Type*} [Fintype D] [DecidableEq D]
def secondLift (c : ℝ) (z : ℂ) (Y : Matrix (H × D) (H × D) ℂ) :=
  Matrix.of fun i j => if i.1 = j.1 then evolve c Y 6 i j else z * Y i j

end

end AegisOmega.Transfer
