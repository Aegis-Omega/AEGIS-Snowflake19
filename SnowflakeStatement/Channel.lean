/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Frame

@[expose] public section
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Finset Filter

namespace AegisOmega.Transfer
open Matrix Finset Filter CleanRH.AbjadDoubling CleanRH.BaguaH64V1
open AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder Kronecker

/- AegisTransfer.Quadrature -/
def quadrature (M : Finset H) (y : Bool → H → ℝ) (s : H) : ℂ :=
  if s ∈ M then 0 else ((y false s : ℂ) + (y true s : ℂ) * Complex.I) / 8

abbrev PairLaws (D : Type*) := Bool → Laws D

def feed {D : Type*} (S : Finset ℕ) (a : PairLaws D) (r : ℕ)
    (p : Pick r) (i : D) (j : L × D) (b : Bool) : H → ℝ := switched S (a b i j) r p

def raw {D : Type*} (S : Finset ℕ) (a : PairLaws D) (r : ℕ)
    (p : Pick r) (M : Finset H) : Matrix (H × D) (L × D) ℂ :=
  Matrix.of fun i j => quadrature M (feed S a r p i.2 j) i.1

/- AegisTransfer.Modes -/
section
variable {D : Type*} [Fintype D] [DecidableEq D]
def unitBit (k : ℕ) : H := ⟨(2^k) % 64, Nat.mod_lt _ (by decide)⟩

def kick (c : ℝ) (k : ℕ) (Y : Matrix (H × D) (H × D) ℂ) :
    Matrix (H × D) (H × D) ℂ :=
  Matrix.of fun i j =>
    (((1+c)/2 : ℝ):ℂ) * Y i j + (((1-c)/2 : ℝ):ℂ) *
      Y (mix (unitBit k) i.1, i.2) (mix (unitBit k) j.1, j.2)

def evolve (c : ℝ) (Y : Matrix (H × D) (H × D) ℂ) :
    ℕ → Matrix (H × D) (H × D) ℂ
  | 0 => Y
  | k+1 => kick c k (evolve c Y k)

end

/- AegisTransfer.Evolution -/
section
variable {D : Type*} [Fintype D] [DecidableEq D]
def cut (M : Finset H) (Y : Matrix (H × D) (H × D) ℂ) :=
  Matrix.of fun i j => if i.1 ∈ M ∨ j.1 ∈ M then 0 else Y i j

end

end AegisOmega.Transfer
