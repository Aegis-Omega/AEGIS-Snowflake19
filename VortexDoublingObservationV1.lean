module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Observing modular doubling one bit at a time

The doubling map from `VortexMod9V1` is written using canonical representatives
so the observed bit is unambiguous. Read the carry before each doubling. The
first reading is the most significant digit of the resulting binary word.
-/

namespace CleanRH.AbjadDoubling

variable {m : ℕ}

/-- Double the representative and reduce modulo the given modulus. -/
def step (x : Fin m) : Fin m := ⟨2 * x.val % m, Nat.mod_lt _ x.pos⟩

/-- The carry equals one exactly when doubling crosses the modulus. -/
def carry (x : Fin m) : Fin 2 :=
  ⟨2 * x.val / m, (Nat.div_lt_iff_lt_mul x.pos).2 (Nat.mul_lt_mul_of_pos_left x.isLt (Nat.succ_pos 1))⟩

/-- Numerical value of the first k bits, including any leading zeroes. -/
def word (k : ℕ) (x : Fin m) : ℕ :=
  match k with
  | 0 => 0
  | n + 1 => 2^n * (carry x).val + word n (step x)

theorem iterate_val (n : ℕ) (x : Fin m) : (step^[n] x).val = 2^n * x.val % m := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change 2 * (step^[n] x).val % m = _
    rw [ih, Nat.mul_mod_mod, pow_succ]
    congr 1
    ring

/-- The packed observations are the first k binary digits of x/m. -/
theorem word_eq_div (k : ℕ) (x : Fin m) : word k x = 2^k * x.val / m := by
  induction k generalizing x with
  | zero => simp [word, Nat.div_eq_of_lt x.isLt]
  | succ k ih =>
    have h : 2^(k+1) * x.val = m * (2^k * (carry x).val) + 2^k * (step x).val := by
      calc
        _ = 2^k * (2 * x.val) := by rw [pow_succ, Nat.mul_assoc]
        _ = 2^k * (m * (2 * x.val / m) + 2 * x.val % m) :=
          congrArg (fun t => 2^k * t) (Nat.div_add_mod (2*x.val) m).symm
        _ = _ := by dsimp only [step, carry]; ring
    rw [word, ih, h, Nat.mul_add_div x.pos]

/-- Exactly the initial residues compatible with a possibly incomplete reading. -/
theorem word_eq_iff (k w : ℕ) (x : Fin m) :
    word k x = w ↔ m*w ≤ 2^k*x.val ∧ 2^k*x.val < m*(w+1) := by
  rw [word_eq_div, Nat.div_eq_iff x.pos]
  rw [Nat.mul_comm w m, Nat.mul_add, Nat.mul_one]
  have := x.pos
  omega

/-- Integer ceiling of m*w/2^k. Only attainable words need to decode to states. -/
def decode (m k w : ℕ) : ℕ := (m * w + (2^k - 1)) / 2^k

theorem decode_word (k : ℕ) (hm : m ≤ 2^k) (x : Fin m) :
    decode m k (word k x) = x.val := by
  rw [decode, word_eq_div]
  let s := 2^k
  change (m * (s*x.val / m) + (s-1)) / s = x.val
  have hs : 0 < s := Nat.pow_pos (by decide : 0 < 2)
  have hr := Nat.mod_lt (s*x.val) x.pos
  have hq := Nat.div_add_mod (s*x.val) m
  change m ≤ s at hm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm x.val s]
    omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm x.val s]
    omega

/-- The carry observer attains exactly the binary information bound. -/
theorem word_injective_iff (k : ℕ) :
    Function.Injective (word (m := m) k) ↔ m ≤ 2^k := by
  constructor
  · intro hinj
    by_contra! h
    have hp : 0 < 2^k := Nat.pow_pos (by decide : 0 < 2)
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨1, by omega⟩
    have hab : word k a = word k b := by
      simp [word_eq_div, a, b, Nat.div_eq_of_lt h]
    have hval := congrArg Fin.val (hinj hab)
    exact Nat.zero_ne_one hval
  · intro hm x y h
    apply Fin.ext
    simpa only [decode_word k hm] using congrArg (decode m k) h

/-- Every injective binary encoding of fixed length has this lower bound. -/
theorem any_binary_code_bound (k : ℕ) (code : Fin m → Fin (2^k))
    (h : Function.Injective code) : m ≤ 2^k := by
  simpa using Fintype.card_le_of_injective code h

/-- The decoded initial state determines the residue at every horizon. -/
theorem predict_from_word (k n : ℕ) (hm : m ≤ 2^k) (x : Fin m) :
    (step^[n] x).val = 2^n * decode m k (word k x) % m := by
  rw [decode_word k hm, iterate_val]

/-- Relation between canonical representatives and the ring form of doubling. -/
theorem step_cast (x : Fin m) : ((step x).val : ZMod m) = 2 * (x.val : ZMod m) := by
  simp [step, ZMod.natCast_mod]

private theorem mul_modEq_iff {a b c m : ℕ} (hm : 0 < m) :
    c * a ≡ c * b [MOD m] ↔ a ≡ b [MOD m / m.gcd c] := by
  refine ⟨Nat.ModEq.cancel_left_div_gcd hm, fun hab => ?_⟩
  have h := (hab.mul_left' (m.gcd c)).mul_left (c / m.gcd c)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left m c), ← Nat.mul_assoc, ← Nat.mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right m c)] at h

/-- Two initial states have the same specified future precisely when their reduced residues agree. -/
theorem same_horizon_iff {m : ℕ} (h : ℕ) (x y : Fin m) :
    step^[h] x = step^[h] y ↔ x.val ≡ y.val [MOD m / m.gcd (2^h)] := by
  rw [Fin.ext_iff, iterate_val, iterate_val]
  exact mul_modEq_iff x.pos

/-- The exact number of labels needed to predict the full residue at horizon h.
The decoder is total, including on unused labels. -/
theorem horizon_code_iff {m : ℕ} (hm : 0 < m) (h q : ℕ) :
    (∃ (enc : Fin m → Fin q) (dec : Fin q → Fin m), ∀ x, dec (enc x) = step^[h] x) ↔
      m / m.gcd (2^h) ≤ q := by
  let s := m / m.gcd (2^h)
  have hs : 0 < s := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hm)
  constructor
  · rintro ⟨enc, dec, hdec⟩
    let rep : Fin s → Fin m := Fin.castLE (Nat.div_le_self _ _)
    have hi : Function.Injective (fun i => enc (rep i)) := by
      intro i j hij
      have he : step^[h] (rep i) = step^[h] (rep j) :=
        (hdec _).symm.trans ((congrArg dec hij).trans (hdec _))
      exact Fin.ext (((same_horizon_iff h _ _).mp he).eq_of_lt_of_lt i.isLt j.isLt)
    simpa using Fintype.card_le_of_injective _ hi
  · intro hsq
    let enc (x : Fin m) : Fin q := ⟨x.val % s, lt_of_lt_of_le (Nat.mod_lt _ hs) hsq⟩
    let dec (w : Fin q) : Fin m := ⟨2^h * w.val % m, Nat.mod_lt _ hm⟩
    refine ⟨enc, dec, fun x => Fin.ext ?_⟩
    rw [iterate_val]
    exact (mul_modEq_iff hm).mpr (Nat.mod_modEq x.val s)

/-- A fixed-length unrestricted binary encoder has 2^k possible labels. -/
theorem horizon_bits_iff {m : ℕ} (hm : 0 < m) (h k : ℕ) :
    (∃ (enc : Fin m → Fin (2^k)) (dec : Fin (2^k) → Fin m),
      ∀ x, dec (enc x) = step^[h] x) ↔ m / m.gcd (2^h) ≤ 2^k :=
  horizon_code_iff hm h (2^k)

/-- A single initial message suffices for every future time starting at h. -/
theorem tail_bits_iff (hm : 0 < m) (h k : ℕ) :
    (∃ (enc : Fin m → Fin (2^k)) (dec : ℕ → Fin (2^k) → Fin m),
      ∀ x t, dec t (enc x) = step^[h+t] x) ↔ m / m.gcd (2^h) ≤ 2^k := by
  constructor
  · rintro ⟨enc, dec, he⟩
    exact (horizon_bits_iff hm h k).mp ⟨enc, dec 0, fun x => by simpa using he x 0⟩
  · intro hsize
    obtain ⟨enc, dec, he⟩ := (horizon_bits_iff hm h k).mpr hsize
    refine ⟨enc, fun t w => step^[t] (dec w), fun x t => ?_⟩
    change step^[t] (dec (enc x)) = step^[h+t] x
    rw [he, Nat.add_comm h t, Function.iterate_add_apply]

/-- A prescribed carry sensor can predict a nonconstant future for all seeds
only once its prefix is long enough to identify the initial residue itself. -/
theorem carry_predicts_iff (hm : 0 < m) (h k : ℕ) :
    (∃ dec : ℕ → Fin m, ∀ x, dec (word k x) = step^[h] x) ↔
      m ≤ 2^k ∨ m ∣ 2^h := by
  constructor
  · rintro ⟨dec, he⟩
    by_cases hk : m ≤ 2^k
    · exact Or.inl hk
    · right
      have hl := Nat.lt_of_not_ge hk
      have hp : 0 < 2^k := Nat.pow_pos (by decide : 0 < 2)
      let a : Fin m := ⟨0, hm⟩
      let b : Fin m := ⟨1, by omega⟩
      have hw : word k b = word k a := by
        simp [word_eq_div, a, b, Nat.div_eq_of_lt hl]
      have hv := congrArg Fin.val ((he b).symm.trans ((congrArg dec hw).trans (he a)))
      exact Nat.dvd_of_mod_eq_zero (by simpa [iterate_val, a, b] using hv)
  · rintro (hk | hd)
    · exact ⟨fun w => ⟨2^h * decode m k w % m, Nat.mod_lt _ hm⟩,
        fun x => Fin.ext (predict_from_word k h hk x).symm⟩
    · refine ⟨fun _ => ⟨0, hm⟩, fun x => Fin.ext ?_⟩
      rw [iterate_val, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)]

namespace Mod12

theorem tail_labels (n : ℕ) : 12 / Nat.gcd 12 (2^(n+2)) = 3 := by
  have h : Nat.gcd 3 (2^n) = 1 := ((by decide : Nat.Coprime 3 2).pow_right n).gcd_eq_one
  rw [pow_add, show (2 : ℕ)^2 = 4 by decide, show 12 = 3*4 by decide, Nat.gcd_mul_right, h]

theorem four_bits_exact : Function.Injective (word (m := 12) 4) ∧
    ¬ Function.Injective (word (m := 12) 3) := by
  simp [word_injective_iff]

theorem same_future_after_two : ∀ x y : ZMod 12,
    (4*x = 4*y ↔ x.val % 3 = y.val % 3) := by decide

/-- The residue modulo three determines the whole tail starting at the second step. -/
theorem two_steps_from_class : ∀ x : ZMod 12,
    4*x = (4 : ZMod 12) * (x.val % 3 : ℕ) := by decide

theorem range_after_two : ∀ x : ZMod 12, 4*x = 0 ∨ 4*x = 4 ∨ 4*x = 8 := by decide

/-- After two steps, a double step is the identity on the three surviving states. -/
theorem eventual_period_two (n : ℕ) (x : ZMod 12) :
    2^(n+4) * x = 2^(n+2) * x := by
  rw [pow_add, pow_add, show (2:ZMod 12)^4 = 2^2 by decide]

/-- The parity of the remaining time selects one of the two tail multipliers. -/
theorem exact_tail (x : ZMod 12) (n : ℕ) :
    2^(n+2) * x = if n % 2 = 0 then 4*x else 8*x := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n ih _ =>
    rw [show n+2+2 = n+4 by omega, eventual_period_two, ih]
    simp

theorem low_bit_after_step (x : Fin 12) : (step x).val % 2 = 0 := by
  change (2 * x.val % 12) % 2 = 0
  omega

end Mod12

namespace Mod101

theorem tail_labels (n : ℕ) : 101 / Nat.gcd 101 (2^n) = 101 := by
  rw [((by decide : Nat.Coprime 101 2).pow_right n).gcd_eq_one, Nat.div_one]

theorem seven_bits_exact : Function.Injective (word (m := 101) 7) ∧
    ¬ Function.Injective (word (m := 101) 6) := by
  simp [word_injective_iff]

/-- Odd modulus lets the parity of the next residue measure today's carry. -/
theorem low_bit_after_step (x : Fin 101) : (step x).val % 2 = (carry x).val := by
  change (2 * x.val % 101) % 2 = 2 * x.val / 101
  have := x.isLt
  omega

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

set_option maxRecDepth 4000 in
theorem orderOf_two : orderOf (2 : ZMod 101) = 100 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  intro p hp hd
  rw [show 100 = (2 * 5) ^ 2 by decide] at hd
  have h : p = 2 ∨ p = 5 :=
    (hp.dvd_mul.mp (hp.dvd_of_dvd_pow hd)).imp
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
  rcases h with rfl | rfl <;> decide

/-- Every nonzero seed returns precisely at the multiples of 100 doublings. -/
theorem return_iff {x : ZMod 101} (hx : x ≠ 0) (k : ℕ) :
    ((2 : ZMod 101) * ·)^[k] x = x ↔ 100 ∣ k := by
  rw [mul_left_iterate_apply, ← orderOf_two, orderOf_dvd_iff_pow_eq_one]
  simp [hx]

theorem minimalPeriod_double {x : ZMod 101} (hx : x ≠ 0) :
    Function.minimalPeriod ((2 : ZMod 101) * ·) x = 100 := by
  apply Nat.dvd_antisymm
  · exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp ((return_iff hx 100).mpr dvd_rfl)
  · exact (return_iff hx _).mp (Function.isPeriodicPt_minimalPeriod _ _)

/-- The quadratic-residue bit, encoded by the signs 1 and -1. -/
noncomputable def tag (x : ZMod 101) : ℤ := quadraticChar (ZMod 101) x

theorem tag_binary {x : ZMod 101} (hx : x ≠ 0) : tag x = 1 ∨ tag x = -1 :=
  quadraticChar_dichotomy hx

theorem tag_one_iff_square {x : ZMod 101} (hx : x ≠ 0) : tag x = 1 ↔ IsSquare x :=
  quadraticChar_one_iff_isSquare hx

theorem tag_two : tag 2 = -1 := by
  unfold tag
  rw [quadraticChar_eq_pow_of_char_ne_two (by rw [ZMod.ringChar_zmod_n]; decide)
    (by decide : (2 : ZMod 101) ≠ 0), ZMod.card]
  decide

/-- At every horizon the observed bit and parity of the horizon determine the tag. -/
theorem tag_iterate (x : ZMod 101) (k : ℕ) :
    tag (((2 : ZMod 101) * ·)^[k] x) = (-1 : ℤ) ^ k * tag x := by
  rw [mul_left_iterate_apply]
  change quadraticChar (ZMod 101) (2 ^ k * x) = (-1 : ℤ) ^ k * tag x
  rw [map_mul, map_pow, show quadraticChar (ZMod 101) 2 = -1 from tag_two]
  rfl

/-- The two distinct seeds 1 and 4 have identical quadratic tags forever. -/
theorem tag_collision (k : ℕ) :
    tag (((2 : ZMod 101) * ·)^[k] 1) = tag (((2 : ZMod 101) * ·)^[k] 4) := by
  have h₁ : tag 1 = 1 := (tag_one_iff_square (by decide)).mpr ⟨1, by decide⟩
  have h₄ : tag 4 = 1 := (tag_one_iff_square (by decide)).mpr ⟨2, by decide⟩
  rw [tag_iterate, tag_iterate, h₁, h₄]

end Mod101
end CleanRH.AbjadDoubling
