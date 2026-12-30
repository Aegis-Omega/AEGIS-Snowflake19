/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Products

/-! Only two decay exponents survive. Modes at the first exponent restrict to a single sign on the half. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


theorem label2 : ∀ x, weight (thin x) ≤ 2 := by decide

theorem degrees : ∀ (x a y : L),
    let t := mix (thin x) (thin a)
    let u := mix (thin x) (thin y)
    t ≠ 0 → weight (mix t (thin y)) ≤ 2 → weight u = weight (mix t u) →
      weight u = 1 ∨ weight u = 2 := by
  intro x;fin_cases x <;> as_aux_lemma => decide

theorem first_axis : ∀ u : H, weight u = 1 → ∀ v : H, weight v = 1 →
    ∀ t : H, t ≠ 0 → weight (mix t u) = 1 → weight (mix t v) = 1 →
      u = v ∨ mix u v = t := by decide

theorem two_degrees {d : H → ℂ} {u t : H} (ht : t ≠ 0)
    (hs : spectrum d t) (hu : hat d u ≠ 0) (he : weight u = weight (mix t u)) :
    weight u = 1 ∨ weight u = 2 := by
  obtain ⟨x,y,rfl,⟨a,ha⟩,b,hb⟩ := hs u hu
  have h : mix (thin x) (thin a) = t := by
    rw [← ha,mix_comm t,mix_cancel]
  have g := degrees x a y
  dsimp only at g
  rw [h,hb] at g
  exact g ht (label2 b) he

theorem relative {u v t r : H} (ht : t ≠ 0)
    (hu : weight u = 1) (hu' : weight (mix t u) = 1)
    (hv : weight v = 1) (hv' : weight (mix t v) = 1)
    {s b : H} (hs : s ∈ side r t) (hb : b ∈ side r t) :
    (W b u:ℂ) * W s v = (W s u:ℂ) * W b v := by
  rcases first_axis u hu v hv t ht hu' hv' with rfl|h
  · ring
  have e : W s t = W b t := by
    rw [← wint_real,← wint_real,mem_side.mp hs,mem_side.mp hb]
  have hvu : v = mix u t := by rw [← h,mix_cancel]
  rw [hvu,W_mix,W_mix,e];push_cast;ring

end AegisOmega.Transfer.Small
