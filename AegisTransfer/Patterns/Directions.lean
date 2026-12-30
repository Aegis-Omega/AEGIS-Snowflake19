/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Plane

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

/-- A direction is the nonzero part of a two-dimensional binary space. -/
def axisA (i : Index71) := mix (thin (quartet i).1) (thin (quartet i).2.1)
def axisB (i : Index71) := mix (thin (quartet i).1) (thin (quartet i).2.2.1)
def axisC (i : Index71) := mix (axisA i) (axisB i)
def bearing (i : Index71) (t : H) :=
  t = axisA i ∨ t = axisB i ∨ t = axisC i

instance (i : Index71) (t : H) : Decidable (bearing i t) := by unfold bearing;infer_instance

theorem axes_data : ∀ i, axisA i ≠ 0 ∧ axisB i ≠ 0 ∧ axisC i ≠ 0 ∧
    axisA i ≠ axisB i ∧ axisA i ≠ axisC i ∧ axisB i ≠ axisC i ∧
    let (x,y,z,w) := quartet i
    x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
    mix (thin x) (thin w) = axisC i := by decide

theorem distinguish : ∀ i j, i ≠ j → ¬ bearing j (axisA i) ∨ ¬ bearing j (axisB i) := by
  decide

def tone (b : Bool) : ℤ := if b then -1 else 1
abbrev Key := Index71 × Bool × Bool
def tile (p : Key) := univ.filter fun s =>
  wint s (axisA p.1) = tone p.2.1 ∧ wint s (axisB p.1) = tone p.2.2

theorem wint_cases (s i : H) : wint s i = 1 ∨ wint s i = -1 := by
  unfold wint;split <;> simp

theorem wint_right (s i j : H) : wint s (mix i j) = wint s i * wint s j := by
  exact_mod_cast (show (wint s (mix i j):ℝ) = (wint s i:ℝ) * (wint s j:ℝ) by
    simp only [wint_real,W_mix])

theorem four_factor (i : Index71) (u s : H) :
    wint (mix s u) (thin (quartet i).1) * imbalance (entries i) u s =
    (1 + wint (mix s u) (axisA i)) * (1 + wint (mix s u) (axisB i)) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := axes_data i
  dsimp only at h
  rcases h with ⟨hxy,hxz,hxw,hyz,hyw,hzw,he⟩
  simp only [imbalance,entries,sum_insert,mem_insert,mem_singleton,hxy,hxz,hxw,hyz,hyw,hzw,
    or_self,not_false_eq_true,sum_singleton]
  simp only [mul_add,← sq,wint_sq,← wint_right]
  rw [he,axisC,wint_right _ (axisA i) (axisB i)]
  unfold axisA axisB
  ring

theorem quartet_member (i : Index71) (u s : H) :
    s ∈ pattern (entries i) u ↔
    wint s (axisA i) = wint u (axisA i) ∧ wint s (axisB i) = wint u (axisB i) := by
  have hn : wint (mix s u) (thin (quartet i).1) ≠ 0 := by
    rcases wint_cases (mix s u) (thin (quartet i).1) with h|h <;> norm_num [h]
  simp only [pattern,mem_filter,mem_univ,true_and]
  rw [← mul_ne_zero_iff_left hn, four_factor, wint_mix,wint_mix]
  rcases wint_cases s (axisA i) with h1|h1 <;>
    rcases wint_cases u (axisA i) with h2|h2 <;>
    rcases wint_cases s (axisB i) with h3|h3 <;>
    rcases wint_cases u (axisB i) with h4|h4 <;> norm_num [h1,h2,h3,h4]

theorem pattern_tile (i : Index71) {u : H} {a b : Bool} (ha : wint u (axisA i) = tone a)
    (hb : wint u (axisB i) = tone b) : pattern (entries i) u = tile (i,a,b) := by
  ext s
  simp only [quartet_member,ha,hb,tile,mem_filter,mem_univ,true_and]

end AegisOmega.Transfer
