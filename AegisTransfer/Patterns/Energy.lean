/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Integer

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

def cost19 (n : L → ℤ) := ∑ x, n x ^ 2

theorem wint_sq (s t : H) : wint s t ^ 2 = 1 := by
  unfold wint
  split <;> norm_num

theorem integral_parseval (n : L → ℤ) :
    ∑ s, zband n s ^ 2 = 64 * cost19 n := by
  have h (x : L) : ∑ s, wint s (thin x) * zband n s = 64 * n x := by
    have e := inverse_general thin_injective (fun y => (n y:ℝ)) x
    simp only [← wint_real,← zband_cast] at e
    exact_mod_cast e
  have hs (s : H) : zband n s ^ 2 =
      ∑ x, wint s (thin x) * zband n s * n x := by
    rw [sq]
    unfold zband
    rw [Finset.sum_mul]
    exact sum_congr rfl fun x _ => by ring
  simp_rw [hs]
  rw [sum_comm]
  simp only [← Finset.sum_mul, h]
  simp only [cost19,Finset.mul_sum,sq,mul_assoc]

theorem point_cs (n : L → ℤ) (s : H) :
    zband n s ^ 2 ≤ 19 * cost19 n := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x => wint s (thin x) * n x)
  simpa [zband, cost19, L, mul_pow,wint_sq] using h

theorem signed_small (w a : ℤ) (hw : w^2 = 1) :
    |w*a| ≤ a^2 := by
  rw [abs_mul,show |w| = 1 by nlinarith [sq_abs w,abs_nonneg w],one_mul]
  have h : a = 0 ∨ a ≤ -1 ∨ 1 ≤ a := by omega
  rcases h with h|h|h <;> apply abs_le.mpr <;> constructor <;> nlinarith

theorem point_integral (n : L → ℤ) (s : H) : |zband n s| ≤ cost19 n :=
  (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun _ _ => signed_small _ _ (wint_sq _ _)))

theorem two_exceptions {n : L → ℤ} {M G : Finset H} (hc : M.card ≤ 17)
    (h0 : ∀ s ∉ M, zband n s = 0) (hg : G ⊆ M) (hs : 15 ≤ G.card)
    (hp : ∀ s ∈ G, zband n s = 4 ∨ zband n s = -4) {B : ℤ} (hb : 0 ≤ B)
    (he : ∀ s, zband n s ^ 2 ≤ B) : 64 * cost19 n ≤ 240 + 2 * B := by
  obtain ⟨F,hf,hf'⟩ := exists_subset_card_eq hs
  have hfm := hf.trans hg
  have ha : ∑ s ∈ F, zband n s ^ 2 = 240 := by
    calc
      _ = ∑ _ ∈ F, (16:ℤ) := by
        refine sum_congr rfl fun i hi => ?_
        rcases hp i (hf hi) with h|h <;> norm_num [h]
      _ = 240 := by simp [hf']
  have hcard : ((M \ F).card:ℤ) ≤ 2 := by rw [card_sdiff_of_subset hfm,hf'];omega
  have he' : ∑ s ∈ M \ F, zband n s ^ 2 ≤ 2 * B := calc
    _ ≤ ∑ _ ∈ M \ F, B := sum_le_sum (fun i _ => he i)
    _ = ((M \ F).card:ℤ) * B := by simp
    _ ≤ 2*B := mul_le_mul_of_nonneg_right hcard hb
  have hu : ∑ s ∈ M, zband n s ^ 2 = ∑ s, zband n s ^ 2 :=
    sum_subset (subset_univ M) (fun i _ hi => by rw [h0 i hi];norm_num)
  rw [← integral_parseval,← hu,← sum_sdiff hfm,ha]
  linarith

/-- A support of at most 17 forces the witness to cost exactly four. -/
theorem forced_cost {n : L → ℤ} {M G : Finset H} (hc : M.card ≤ 17)
    (h0 : ∀ s ∉ M, zband n s = 0) (hg : G ⊆ M) (hs : 15 ≤ G.card)
    (hp : ∀ s ∈ G, zband n s = 4 ∨ zband n s = -4) : cost19 n = 4 := by
  have hpos : 0 ≤ cost19 n := sum_nonneg (fun _ _ => sq_nonneg _)
  have h1 := two_exceptions hc h0 hg hs hp (show 0 ≤ 19 * cost19 n by positivity) (point_cs n)
  have h2 := two_exceptions hc h0 hg hs hp (sq_nonneg (cost19 n)) fun s =>
    (sq_le_sq.mpr ((point_integral n s).trans (le_abs_self _)))
  obtain ⟨s,h⟩ := card_pos.mp (show G.card > 0 by omega)
  have hl := point_integral n s
  have low : 4 ≤ cost19 n := by
    rcases hp s h with e|e <;> norm_num [e] at hl <;> exact hl
  have up : cost19 n ≤ 9 := by omega
  by_contra! he
  have : 5 ≤ cost19 n := by omega
  nlinarith

end AegisOmega.Transfer
