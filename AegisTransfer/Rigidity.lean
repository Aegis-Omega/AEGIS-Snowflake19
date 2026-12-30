/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Walsh

/-! Classification of all diagonal metrics and sharp erasure limits for
the rotation-compatible code. No positivity assumption on the weights. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 540000

def Tight (w : H → ℝ) (g : ℝ) : Prop :=
  ∀ x y : L, (∑ s, w s * W s (encode x) * W s (encode y)) =
    if x = y then g else 0

theorem moment_pair (w : H → ℝ) (x y : L) :
    moment w (mix (encode x) (encode y)) =
    ∑ s, w s * W s (encode x) * W s (encode y) := by
  unfold moment
  exact sum_congr rfl fun i _ => by rw [W_mix]; ring

theorem tight_spectrum (w : H → ℝ) (g : ℝ) :
    Tight w g ↔ ∀ t, t ≠ 63 → moment w t = if t = 0 then g else 0 := by
  constructor
  · intro h t ht
    obtain ⟨x,y,rfl⟩ := (differences t).mpr ht
    simp only [moment_pair, h x y, mix_eq_zero, encode_injective.eq_iff]
  · intro h x y
    rw [← moment_pair, h _ (no_complements x y)]
    simp only [mix_eq_zero, encode_injective.eq_iff]

/-- Only the trivial and the all-six frequencies can contribute.
The scalar on each parity is free subject to the sum constraint. -/
theorem tight_iff (w : H → ℝ) (g : ℝ) :
    Tight w g ↔ ∃ d : ℝ, ∀ s : H, 64 * w s = g + d * W s 63 := by
  rw [tight_spectrum]
  constructor
  · intro h
    have m (t : H) : moment w t =
        (if t = 0 then g else 0) + (if t = 63 then moment w 63 else 0) := by
      by_cases ht : t = 63
      · subst t; norm_num
      · rw [h _ ht, ite_eq_right ht, add_zero]
    refine ⟨moment w 63, fun s => ?_⟩
    rw [← inversion]
    conv_lhs => arg 2; ext t; rw [m t]
    simp only [mul_add, sum_add_distrib]
    simp [mul_comm]
  · rintro ⟨d, hd⟩ t ht
    have he : 64 * moment w t =
        g * (∑ s, W s t) + d * ∑ s, W s 63 * W s t := by
      simp only [moment, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_left_comm, hd s]
      ring
    rw [W_sum, W_gram, ite_eq_right (Ne.symm ht)] at he
    by_cases h : t = 0 <;> simp only [h, ↓reduceIte] at he ⊢ <;> linarith

theorem tight_constant_on_parity {w : H → ℝ} {g : ℝ} (h : Tight w g)
    {i j : H} (he : parity i = parity j) : w i = w j := by
  obtain ⟨d,hd⟩ := (tight_iff w g).mp h
  have hi := hd i
  have hj := hd j
  rw [parity_sign, he] at hi
  rw [parity_sign] at hj
  linarith

def active (w : H → ℝ) : Finset H := univ.filter (fun s => w s ≠ 0)

theorem attained (b : Bool) :
    Tight (fun s => if parity s = b then 1 else 0) 32 := by
  intro x y
  simpa [sector, sum_filter, ite_mul] using sector_gram b x y

theorem active_lower {w : H → ℝ} {g : ℝ} (h : Tight w g) (hg : g ≠ 0) :
    ∃ b, sector b ⊆ active w := by
  have hw : ∃ s, w s ≠ 0 := by
    by_contra! hn
    exact hg (by simpa [hn,eq_comm] using h 0 0)
  obtain ⟨i,hi⟩ := hw
  refine ⟨parity i, fun j hj => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [tight_constant_on_parity h ((mem_sector _ _).mp hj)]
  exact hi

theorem sharp_32 {w : H → ℝ} {g : ℝ} (h : Tight w g) (hg : g ≠ 0) :
    32 ≤ (active w).card ∧
    ((active w).card = 32 ↔ ∃ b, active w = sector b) := by
  obtain ⟨b,hb⟩ := active_lower h hg
  refine ⟨by simpa only [sector_size] using card_le_card hb,?_,?_⟩
  · intro hc
    exact ⟨b,(eq_of_subset_of_card_le hb (by rw [hc, sector_size])).symm⟩
  · rintro ⟨p,hp⟩; rw [hp, sector_size]

/-- An equality case even when diagonal reweighting is allowed. -/
theorem sharp_weights {w : H → ℝ} {g : ℝ} (h : Tight w g) (hg : g ≠ 0)
    (hc : (active w).card = 32) :
    ∃ b, ∀ s, w s = if parity s = b then g / 32 else 0 := by
  obtain ⟨b,hb⟩ := (sharp_32 h hg).2.mp hc
  have m0 : ∑ i, w i = g := by
    have m := (tight_spectrum _ _).mp h 0 (by decide)
    simpa [moment] using m
  have m1 : ∑ i ∈ sector b, w i = g := by
    rw [← hb, ← m0]
    exact sum_subset (subset_univ _) fun i hi hn => by simpa [active] using hn
  refine ⟨b, fun s => ?_⟩
  by_cases hs : parity s = b
  · have hflat : (∑ i ∈ sector b, w i) = ∑ _i ∈ sector b, w s :=
      sum_congr rfl fun i hi =>
        tight_constant_on_parity h (((mem_sector _ _).mp hi).trans hs.symm)
    rw [hflat, sum_const, sector_size, nsmul_eq_mul] at m1
    rw [ite_eq_left hs]
    push_cast at m1
    linarith
  · have hn : s ∉ active w := by simpa [hb] using hs
    rw [ite_eq_right hs]
    simpa [active] using hn

end AegisOmega.Transfer
