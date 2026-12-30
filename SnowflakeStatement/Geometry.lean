/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import SnowflakeStatement.Arithmetic

@[expose] public section
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Finset Filter

namespace CleanRH.AbjadDoubling
variable {m : ℕ}

def step (x : Fin m) : Fin m := ⟨2 * x.val % m, Nat.mod_lt _ x.pos⟩

def carry (x : Fin m) : Fin 2 :=
  ⟨2 * x.val / m, (Nat.div_lt_iff_lt_mul x.pos).2 (Nat.mul_lt_mul_of_pos_left x.isLt (Nat.succ_pos 1))⟩

def word (k : ℕ) (x : Fin m) : ℕ :=
  match k with
  | 0 => 0
  | n + 1 => 2^n * (carry x).val + word n (step x)

end CleanRH.AbjadDoubling

namespace AegisOmega.Transfer
open Matrix Finset Filter CleanRH.AbjadDoubling CleanRH.BaguaH64V1
open AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder Kronecker

/- AegisTransfer.Geometry -/
abbrev L := ZMod 19

abbrev H := Fin 64

def mix (a b : H) : H :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt⟩

def roll (x : H) : H := ⟨x.val / 2 + 32 * (x.val % 2),
  show x.val / 2 + 32 * (x.val % 2) < 32 + 32 * 1 from
    Nat.add_lt_add_of_lt_of_le
      ((Nat.div_lt_iff_lt_mul (Nat.succ_pos 1)).2 (show x.val < 32 * 2 from x.isLt))
      (Nat.mul_le_mul_left 32 (Nat.le_of_lt_succ (Nat.mod_lt x.val (Nat.succ_pos 1))))⟩

def collect (b : L → Bool) : ℕ → L → ℕ
  | 0, _ => 0
  | n+1, x => (if b x then 1 else 0) + 2 * collect b n (8*x)

/- AegisTransfer.Walsh -/
abbrev W := baguaValue

/- AegisTransfer.Tensor -/
section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
def liftOp (A : Matrix J I ℂ) (ρ : Matrix I I ℂ) := A * ρ * Aᴴ

def extendBy (A : Matrix J I ℂ) (D : Type*) [DecidableEq D] : Matrix (J × D) (I × D) ℂ :=
  A ⊗ₖ (1 : Matrix D D ℂ)

end

/- AegisTransfer.Columns -/
abbrev Pick (r : ℕ) := ℕ → H → CellPick r

abbrev Weights := ℕ → ℝ

def legal (S : Finset ℕ) (k : ℕ) (a : Weights) :=
  (∀ d, 0 ≤ a d ∧ a d ≤ (k:ℝ)⁻¹) ∧
  (∀ d ∉ S, a d = 0) ∧ (∑ d ∈ S, a d) = 1

def radius (r : ℕ) : ℝ := 1/7100000 * meshScale 1 (r^4)

/- AegisTransfer.Synthesis -/
abbrev Laws (D : Type*) := D → L × D → Weights

/- AegisTransfer.Certificate -/
def wint (s i : H) : ℤ := if odd i.val s.val then -1 else 1

/- AegisTransfer.Switch -/
def two (x : L) : Bool := decide (word 2 (m := 19) ⟨x.val, ZMod.val_lt x⟩ = 1)

def thin (x : L) : H :=
  ⟨collect two 6 x, (by decide : ∀ t : L, collect two 6 t < 64) x⟩

def wireT (i : H) := mix (roll^[2] i) (mix (roll^[3] i) (roll^[5] i))

/- AegisTransfer.Unified -/
def switched (S : Finset ℕ) (a : Weights) (r : ℕ) (p : Pick r) (s : H) : ℝ :=
  64 * bary S a (fun d => baguaAverage (actualRead baguaLevel r p d)) (wireT s) / radius r

end AegisOmega.Transfer
