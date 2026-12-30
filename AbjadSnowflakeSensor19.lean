module
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Binary sensors on the arithmetic labels modulo 19. The first bit is read
before the first doubling. A sensor is specified by the labels on which it emits true. -/

namespace CleanRH.Snowflake19.Sensor

abbrev Label := ZMod 19
abbrev Observer := Label → Bool

def half (x : Label) : Bool := [1, 2, 4, 5, 9, 12, 13].contains x.val

def tuned (x : Label) : Bool := half x || x.val == 3 || x.val == 8

def readings (s : Observer) (k : ℕ) (x : Label) (i : Fin k) : Bool := s (2^i.val * x)

/-- Try the 19 possible labels. Unattainable streams give none. -/
def decode (s : Observer) {k : ℕ} (bits : Fin k → Bool) : Option Label :=
  ((List.range 19).map (fun n => (n : Label))).find?
    (fun x => List.ofFn (readings s k x) == List.ofFn bits)

set_option maxRecDepth 16000 in
theorem decode_tuned : ∀ x : Label, decode tuned (readings tuned 5 x) = some x := by decide

set_option maxRecDepth 16000 in
theorem decode_half : ∀ x : Label, decode half (readings half 7 x) = some x := by decide

/-- The recovered label predicts the state at each specified horizon. -/
theorem forecast_tuned (h : ℕ) (x : Label) :
    (decode tuned (readings tuned 5 x)).map (fun y => 2^h*y) =
      some (((2 : Label) * ·)^[h] x) := by
  rw [decode_tuned, mul_left_iterate_apply]
  rfl

private theorem injective_of_decodes {s : Observer} {k : ℕ}
    (hc : ∀ x : Label, decode s (readings s k x) = some x) :
    Function.Injective (readings s k) := by
  intro x y hxy
  apply Option.some.inj
  simpa only [hc] using congrArg (decode s) hxy

/-- Restriction to an initial segment preserves every collision. -/
private theorem prefix_eq {s : Observer} {m n : ℕ} (h : m ≤ n) {x y : Label}
    (he : readings s n x = readings s n y) : readings s m x = readings s m y := by
  funext i
  exact congrFun he ⟨i.val, lt_of_lt_of_le i.isLt h⟩

private theorem threshold {s : Observer} {n : ℕ} (hi : Function.Injective (readings s (n+1)))
    {x y : Label} (hxy : x ≠ y) (he : readings s n x = readings s n y) (k : ℕ) :
    Function.Injective (readings s k) ↔ n+1 ≤ k := by
  constructor
  · intro hk
    by_contra! hh
    exact hxy (hk (prefix_eq (by omega : k ≤ n) he))
  · intro hk a b hab
    exact hi (prefix_eq hk hab)

/-- Original sensor: 4 and 13 both read 100100; their seventh bits differ. -/
theorem half_six_collision :
    readings half 6 4 = readings half 6 13 ∧
    readings half 7 4 6 = true ∧ readings half 7 13 6 = false := by
  constructor
  · funext i; revert i; decide
  · decide

/-- Tuned sensor: 3 and 5 both read 1011; their fifth bits differ. -/
theorem tuned_four_collision :
    readings tuned 4 3 = readings tuned 4 5 ∧
    readings tuned 5 3 4 = false ∧ readings tuned 5 5 4 = true := by
  constructor
  · funext i; revert i; decide
  · decide

theorem half_injective_iff (k : ℕ) : Function.Injective (readings half k) ↔ 7 ≤ k :=
  threshold (injective_of_decodes decode_half) (by decide : (4 : Label) ≠ 13) half_six_collision.1 k

theorem tuned_injective_iff (k : ℕ) : Function.Injective (readings tuned k) ↔ 5 ≤ k :=
  threshold (injective_of_decodes decode_tuned) (by decide : (3 : Label) ≠ 5) tuned_four_collision.1 k

def flip (a : Label) (s : Observer) (x : Label) : Bool := if x = a then !s x else s x

theorem tuned_eq_two_flips : tuned = flip 8 (flip 3 half) := by
  funext x
  revert x
  decide

/-- Four binary samples cannot distinguish all nineteen states for any observer. -/
theorem four_bits_impossible (s : Observer) : ¬ Function.Injective (readings s 4) := by
  intro hi
  have h := Fintype.card_le_of_injective _ hi
  simp [ZMod.card] at h

/-- Every possible single flip preserves a five-bit collision for at least one
of the pairs (0,17) and (4,13), including a flip at the fixed point zero. -/
theorem single_flip_collision (a : Label) :
    readings (flip a half) 5 0 = readings (flip a half) 5 17 ∨
    readings (flip a half) 5 4 = readings (flip a half) 5 13 := by
  have ht : ∀ b : Label,
      (∀ i : Fin 5, readings (flip b half) 5 0 i = readings (flip b half) 5 17 i) ∨
      (∀ i : Fin 5, readings (flip b half) 5 4 i = readings (flip b half) 5 13 i) := by decide
  exact (ht a).imp funext funext

theorem no_single_flip_suffices (a : Label) : ¬ Function.Injective (readings (flip a half) 5) := by
  intro hi
  rcases single_flip_collision a with he | he
  · exact (by decide : (0 : Label) ≠ 17) (hi he)
  · exact (by decide : (4 : Label) ≠ 13) (hi he)

end CleanRH.Snowflake19.Sensor

#print axioms CleanRH.Snowflake19.Sensor.decode_tuned
#print axioms CleanRH.Snowflake19.Sensor.forecast_tuned
#print axioms CleanRH.Snowflake19.Sensor.half_injective_iff
#print axioms CleanRH.Snowflake19.Sensor.tuned_injective_iff
#print axioms CleanRH.Snowflake19.Sensor.no_single_flip_suffices
#print axioms CleanRH.Snowflake19.Sensor.four_bits_impossible
#print axioms CleanRH.Snowflake19.Sensor.tuned_eq_two_flips
