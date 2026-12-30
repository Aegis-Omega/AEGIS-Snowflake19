/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Reconstruction

/-! The same code is optimal for the worst independent bit-flip mode.
The binary kernel of the bucket map has four words. Its three nonzero
words 23, 43, 60 all have Hamming weight four. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset CleanRH.BaguaH64V1
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def weight (w : H) := popc 6 w.val
def gapBits (e : L → H) (x y : L) := weight (mix (e x) (e y))

def bucket (w : H) : Fin 16 :=
  ⟨(w.val ^^^ ([0,23,43,60] : List ℕ).getD (w.val/16) 0) % 16, Nat.mod_lt _ (by decide)⟩

theorem same_bucket : ∀ s t : H, s ≠ t → bucket s = bucket t → weight (mix s t) = 4 := by
  decide

/-- Seventeen distinct columns already force a pair at distance exactly four. -/
theorem forced_pair {I : Type*} [Fintype I] (hc : 16 < Fintype.card I) {e : I → H}
    (he : Function.Injective e) :
    ∃ x y : I, x ≠ y ∧ weight (mix (e x) (e y)) = 4 := by
  have hn : ¬ Function.Injective (bucket ∘ e) := by
    intro hi
    exact (not_le.mpr hc) (by simpa using Fintype.card_le_of_injective _ hi)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,h,hxy⟩ := hn
  exact ⟨x,y,hxy,same_bucket _ _ (he.ne hxy) h⟩

theorem diameter_four : ∀ x y, gapBits thin x y ≤ 4 := by decide

theorem old_diameter :
    (∀ x y, gapBits encode x y ≤ 5) ∧ ∃ x y, gapBits encode x y = 5 := by decide

theorem exact_diameter :
    (∀ x y, gapBits thin x y ≤ 4) ∧
    ∀ e : L → H, Function.Injective e → ∃ x y, x ≠ y ∧ gapBits e x y = 4 :=
  ⟨diameter_four, fun _ he => forced_pair (by decide) he⟩

/-- Bound on every mode and universal matching upper bound on the minimum. -/
theorem optimal_mode {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (∀ x y, c^4 ≤ c^(gapBits thin x y)) ∧
    ∀ e : L → H, Function.Injective e → ∃ x y, x ≠ y ∧ c^(gapBits e x y) = c^4 := by
  refine ⟨fun x y => pow_le_pow_of_le_one hc hc1 (diameter_four x y),fun e he => ?_⟩
  obtain ⟨x,y,h,heq⟩ := exact_diameter.2 e he
  exact ⟨x,y,h,by rw [heq]⟩

end AegisOmega.Transfer
