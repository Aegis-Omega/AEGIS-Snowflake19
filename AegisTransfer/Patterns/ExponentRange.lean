/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Minor

/-! In the diagonal rows only distinct Walsh differences can contribute to a determinant.
Among 19 distinct labels the total weight is at least 30. If their weights are at most
four, it is at most 72. Thus the positive roots are governed by degree at most 42. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.Response
open Finset Matrix Polynomial
set_option maxHeartbeats 700000
set_option maxRecDepth 22000

theorem weight_window {f : L → H} (hi : Function.Injective f)
    (hb : ∀ i, weight (f i) ≤ 4) :
    30 ≤ ∑ i, weight (f i) ∧ (∑ i, weight (f i)) ≤ 72 := by
  have total (g : H → ℕ) : (∑ i, g (f i)) ≤ ∑ s, g s := by
    rw [← sum_image (s:=univ) (f:=g) hi.injOn]
    exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have lo := total (fun s => 2 - weight s)
  have up := total (fun s => if weight s = 4 then 1 else 0)
  rw [show (∑ s : H, (2 - weight s)) = 8 by decide] at lo
  rw [show (∑ s : H, (if weight s = 4 then 1 else 0)) = 15 by decide] at up
  have a : (∑ _ : L, 2) ≤ ∑ i, (weight (f i) + (2 - weight (f i))) :=
    sum_le_sum (fun i _ => by omega)
  have b : (∑ i, weight (f i)) ≤ ∑ i, (3 + (if weight (f i) = 4 then 1 else 0)) :=
    sum_le_sum (fun i _ => by have := hb i;split <;> omega)
  rw [sum_add_distrib] at a b
  rw [show (∑ _ : L, 2) = 38 by decide] at a
  rw [show (∑ _ : L, 3) = 57 by decide] at b
  omega

def toneIndex (x : Col) : H := mix (thin x.1) (thin x.2)

def bandRow (v : L → H) (i : Col) (h : H) (x : Col) : ℤ :=
  if i.1 = i.2 then (if h = toneIndex x then 1 else 0)
  else if h = 0 then signs v i.1 x.1 * signs v i.2 x.2 else 0

def exponent (i : Col) (h : H) : ℕ := if i.1 = i.2 then weight h else 0
def waveSign (v : L → H) (i : Col) (h : H) : ℤ :=
  if i.1 = i.2 then wint (v i.1) h else 1

def component (v : L → H) (i : Col) (h : H) (x : Col) : ℤ[X] :=
  (C (waveSign v i h) * X ^ exponent i h) * C (bandRow v i h x)

theorem component_sum (v : L → H) (i : Col) :
    minor v i = ∑ h, component v i h := by
  funext x
  rw [Finset.sum_apply]
  obtain ⟨a,b⟩ := i
  by_cases e : a = b
  · subst b
    rw [sum_eq_single (toneIndex x)]
    · simp [component,minor,bandRow,exponent,waveSign,toneIndex,signs,wint_right,gapBits]
    · intro h _ hn
      simp [component,bandRow,hn]
    · simp
  · rw [sum_eq_single 0]
    · simp [component,minor,bandRow,exponent,waveSign,e]
    · intro h _ hn
      simp [component,bandRow,e,hn]
    · simp

def bandTable (v : L → H) (f : Col → H) : Matrix Col Col ℤ :=
  Matrix.of fun i => bandRow v i (f i)

theorem surviving {v : L → H} {f : Col → H} (hd : (bandTable v f).det ≠ 0) :
    30 ≤ ∑ i, exponent i (f i) ∧ (∑ i, exponent i (f i)) ≤ 72 := by
  have hi : Function.Injective (fun i : L => f (i,i)) := by
    intro i j e
    by_contra hn
    apply hd
    refine det_zero_of_row_eq (i:=(i,i)) (j:=(j,j)) (by simp [hn]) ?_
    funext x
    change f (i,i) = f (j,j) at e
    simp [bandTable,bandRow,e]
  have hb (i : L) : weight (f (i,i)) ≤ 4 := by
    by_contra hn
    apply hd
    refine det_eq_zero_of_row_eq_zero (i,i) fun x => ?_
    have bad : f (i,i) ≠ toneIndex x :=
      fun e => hn (e.symm ▸ (show weight (toneIndex x) ≤ 4 from diameter_four _ _))
    simp [bandTable,bandRow,bad]
  have step : (∑ i, exponent i (f i)) = ∑ i : L, weight (f (i,i)) := by
    rw [Fintype.sum_prod_type]
    simp [exponent]
  rw [step]
  exact weight_window hi hb

end AegisOmega.Transfer.Response

