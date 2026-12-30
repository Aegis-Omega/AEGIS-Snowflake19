/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import VortexDoublingObservationV1
public import AbjadSnowflake19

/-! From the carry of the original modular doubling map to six cyclic sites.
A site reads the next three carries as a number in base eight. -/
@[expose] public section
namespace AegisOmega.Transfer
open CleanRH.AbjadDoubling CleanRH.Snowflake19
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

abbrev L := ZMod 19
abbrev H := Fin 64

def mix (a b : H) : H :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt⟩

theorem mix_comm (a b : H) : mix a b = mix b a := Fin.ext (Nat.xor_comm _ _)
theorem mix_assoc (a b c : H) : mix (mix a b) c = mix a (mix b c) :=
  Fin.ext (Nat.xor_assoc _ _ _)
@[simp] theorem mix_eq_zero (a b : H) : mix a b = 0 ↔ a = b := by
  rw [Fin.ext_iff, Fin.ext_iff (a := a) (b := b)]
  change a.val ^^^ b.val = 0 ↔ a.val = b.val
  constructor
  · intro h
    rw [← Nat.xor_zero a.val, ← Nat.xor_self b.val, ← Nat.xor_assoc, h, Nat.zero_xor]
  · intro h
    rw [h, Nat.xor_self]
@[simp] theorem mix_same (a : H) : mix a a = 0 := (mix_eq_zero _ _).mpr rfl
@[simp] theorem mix_zero (a : H) : mix a 0 = a := by
  exact Fin.ext (Nat.xor_zero _)
@[simp] theorem zero_mix (a : H) : mix 0 a = a := by rw [mix_comm, mix_zero]
@[simp] theorem mix_cancel (a b : H) : mix a (mix a b) = b := by
  rw [← mix_assoc, mix_same, zero_mix]

def translate (t : H) : Equiv.Perm H where
  toFun := mix t
  invFun := mix t
  left_inv := mix_cancel t
  right_inv := mix_cancel t

def roll (x : H) : H := ⟨x.val / 2 + 32 * (x.val % 2),
  show x.val / 2 + 32 * (x.val % 2) < 32 + 32 * 1 from
    Nat.add_lt_add_of_lt_of_le
      ((Nat.div_lt_iff_lt_mul (Nat.succ_pos 1)).2 (show x.val < 32 * 2 from x.isLt))
      (Nat.mul_le_mul_left 32 (Nat.le_of_lt_succ (Nat.mod_lt x.val (Nat.succ_pos 1))))⟩

def cycle : Equiv.Perm H where
  toFun := roll
  invFun x := ⟨2 * (x.val % 32) + x.val / 32, by omega⟩
  left_inv := by intro x; apply Fin.ext; dsimp [roll]; omega
  right_inv := by intro x; apply Fin.ext; dsimp [roll]; omega

theorem roll_bits : ∀ x : H, ∀ i : Fin 6,
    (roll x).val.testBit i.val = x.val.testBit ((i.val + 1) % 6) := by decide

def gate (u : ℕ) : Bool := decide (1 ≤ u ∧ u ≤ 4)
def sample (x : L) : Bool := gate (word 3 (m := 19) ⟨x.val, ZMod.val_lt x⟩)

theorem three_carries (x : L) :
    sample x = decide (3 ≤ x.val ∧ x.val ≤ 11) := by
  rw [sample, word_eq_div]
  change gate (8 * x.val / 19) = _
  simp only [gate, decide_eq_decide]
  omega

/-- Least significant bit first. Each position is one turn after the preceding one. -/
def collect (b : L → Bool) : ℕ → L → ℕ
  | 0, _ => 0
  | n+1, x => (if b x then 1 else 0) + 2 * collect b n (8*x)

def encode (x : L) : H :=
  ⟨collect sample 6 x, (by decide : ∀ t : L, collect sample 6 t < 64) x⟩

theorem encode_bit : ∀ x : L, ∀ i : Fin 6,
    (encode x).val.testBit i.val = sample (8^i.val * x) := by decide

theorem encode_rotates : ∀ x : L, encode (8*x) = roll (encode x) := by decide

noncomputable def site (p : Cell) : H := encode (encoding p)

theorem rotate_site (p : Cell) : site (rotate p) = roll (site p) := by
  unfold site
  change encode (label (coord (rotate p))) = roll (encode (label (coord p)))
  rw [coord_rotate, label_turn, encode_rotates]

theorem three_steps_site (p : Cell) :
    site (doubleCell (doubleCell (doubleCell p))) = roll (site p) := by
  rw [three_doublings, rotate_site]

theorem encode_injective : Function.Injective encode := by
  change ∀ ⦃x y : L⦄, encode x = encode y → x = y
  decide

theorem site_injective : Function.Injective site := encode_injective.comp encoding.injective

/-- A certificate of pairs for all differences except 63. The last entry is unused. -/
def pair (t : H) : L × L := ([
    (0,0), (1,6), (2,18), (0,3), (5,7), (2,4), (0,17), (4,18),
    (3,8), (7,12), (2,13), (0,8), (0,14), (5,12), (1,16), (1,11),
    (1,17), (2,5), (8,11), (5,18), (3,6), (1,3), (0,1), (0,6),
    (0,16), (0,11), (1,14), (2,10), (2,12), (0,9), (2,15), (7,13),
    (8,10), (0,5), (3,5), (1,4), (1,18), (0,7), (1,2), (2,6),
    (2,16), (2,11), (5,8), (0,10), (0,12), (2,9), (0,15), (3,12),
    (0,2), (3,18), (0,18), (1,7), (12,16), (0,4), (2,17), (1,5),
    (1,15), (3,13), (0,13), (2,8), (2,14), (1,10), (4,8), (0,0)] : List (L × L)).getD t.val (0,0)

theorem pair_ok : ∀ t : H, t ≠ 63 →
    mix (encode (pair t).1) (encode (pair t).2) = t := by decide

theorem no_complements : ∀ x y : L, mix (encode x) (encode y) ≠ 63 := by decide

/-- Sharp difference set. It drives both reconstruction and the converse. -/
theorem differences (t : H) :
    (∃ x y : L, mix (encode x) (encode y) = t) ↔ t ≠ 63 := by
  constructor
  · rintro ⟨x,y,rfl⟩
    exact no_complements x y
  · exact fun h => ⟨_,_,pair_ok t h⟩

/-- Resampling the old one-step sensor at 60° intervals loses information. -/
theorem decimation_loss :
    collect Sensor.tuned 6 1 = collect Sensor.tuned 6 5 ∧
    collect Sensor.tuned 6 5 = collect Sensor.tuned 6 13 ∧
    encode 1 ≠ encode 5 ∧ encode 5 ≠ encode 13 ∧ encode 1 ≠ encode 13 := by decide

end AegisOmega.Transfer
