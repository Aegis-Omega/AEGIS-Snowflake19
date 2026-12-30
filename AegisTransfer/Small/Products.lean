/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Outlier

/-! Spectral support of a quiet diagonal on one sign half, before and after the actual walk. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


/-- A product frequency comes from two labels which both have partners. -/
theorem product_frequency {f g : H → ℂ} {r t u : H}
    (hf : Word f) (hg : Word g) (hfr : confined f r t) (hgr : confined g r t)
    (hu : hat (fun s => f s * g s) u ≠ 0) :
    ∃ x y : L, mix (thin x) (thin y) = u ∧ (∃ a, mix t (thin x) = thin a) ∧
      ∃ b, mix t (thin y) = thin b := by
  obtain ⟨v,rfl⟩ := hf
  have e : hat (fun s => wave v s * g s) u =
      ∑ x, v x * hat g (mix (thin x) u) := by
    simp only [hat,wave,mul_sum,sum_mul,W_mix,Complex.ofReal_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e] at hu
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hu
  have hx' : hat (wave v) (thin x) ≠ 0 := by
    rw [read_label];exact mul_ne_zero (by norm_num) (left_ne_zero_of_mul hx)
  have hg' := right_ne_zero_of_mul hx
  obtain ⟨y,hy⟩ := hat_label hg hg'
  refine ⟨x,y,by rw [← hy,mix_cancel],hat_label ⟨v,rfl⟩ (pair_ne hfr hx'),?_⟩
  rw [hy] at hg'
  exact hat_label hg (pair_ne hgr hg')

def spectrum (d : H → ℂ) (t : H) := ∀ u, hat d u ≠ 0 →
    ∃ x y : L, mix (thin x) (thin y) = u ∧ (∃ a, mix t (thin x) = thin a) ∧
      ∃ b, mix t (thin y) = thin b

theorem square_spectrum {P : Finset H} {w : H → H → ℂ} {r t : H}
    (hw : ∀ p ∈ P, Word (w p)) (h : ∀ p ∈ P, confined (w p) r t) (a : H → ℂ) :
    let d := fun s => ∑ p ∈ P, a p * w p s * star (w p s)
    confined d r t ∧ spectrum d t := by
  intro d
  refine ⟨fun s hs => sum_eq_zero fun i hi => by rw [h i hi _ hs,mul_zero,zero_mul],?_⟩
  intro u hu
  have e : hat d u = ∑ i ∈ P, a i * hat (fun s => w i s * star (w i s)) u := by
    simp only [d,hat,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e] at hu
  obtain ⟨i,hi,hx⟩ := exists_ne_zero_of_sum_ne_zero hu
  exact product_frequency (hw i hi) (word_star (hw i hi)) (h i hi)
    (fun s hs => by simp [h i hi s hs]) (right_ne_zero_of_mul hx)

theorem no_high : ∀ x y : L, weight (mix (thin x) (thin y)) ≤ 4 := by decide

theorem beyond : ∀ u : H, weight u ≤ 1 → 4 < weight (mix 63 u) := by decide

theorem confine_walk {d : H → ℂ} {r t : H} {S : Finset H}
    (hd : confined d r t) (hs : spectrum d t) (hc : (S \ side r t).card ≤ 3)
    {c : ℝ} (h : ∀ s ∉ S, walk c 6 d s = 0) : confined (walk c 6 d) r t := by
  apply three_gap hc h
  intro u hu
  have h63 : hat d (mix 63 u) = 0 := by
    by_contra hn
    obtain ⟨x,y,he,_⟩ := hs _ hn
    have e := no_high x y
    rw [he] at e
    exact not_lt.mpr e (beyond u hu)
  exact ⟨by rw [walk_hat,h63,mul_zero],by rw [walk_hat,pair_identity hd,h63,mul_zero,mul_zero]⟩

theorem equal_weights {c : ℝ} (hc : 0 < c) (hc' : c ≠ 1) {d : H → ℂ} {r t u : H}
    (hd : confined d r t) (hw : confined (walk c 6 d) r t) (hu : hat d u ≠ 0) :
    weight u = weight (mix t u) := by
  have e := pair_identity hw u
  rw [walk_hat,walk_hat,pair_identity hd,mul_left_comm (W r t:ℂ)] at e
  have hn : (W r t:ℂ) * hat d u ≠ 0 := by rw [← pair_identity hd];exact pair_ne hd hu
  apply pow_right_injective₀ hc hc'
  exact_mod_cast (mul_right_cancel₀ hn e).symm

end AegisOmega.Transfer.Small
