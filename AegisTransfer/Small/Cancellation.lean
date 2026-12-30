/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Survivors

/-! After subtracting the common second-degree response, one zero kills the entire correction. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


def rest (c : ℝ) (d : H → ℂ) (u : H) :=
  ((c:ℂ)^weight u - (c:ℂ)^2) * hat d u

theorem rest_eval (c : ℝ) (d : H → ℂ) (s : H) :
    ∑ u, (W s u:ℂ) * rest c d u = 64 * (walk c 6 d s - (c:ℂ)^2 * d s) := by
  rw [mul_sub,mul_left_comm (64:ℂ),← invert,← invert,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [walk_hat,rest]
  ring

theorem rest_mode {d : H → ℂ} {r t : H} (ht : t ≠ 0) (hd : confined d r t)
    (hs : spectrum d t) {c : ℝ} (hc : 0 < c) (hw : confined (walk c 6 d) r t)
    {u : H} (hu : rest c d u ≠ 0) : weight u = 1 ∧ weight (mix t u) = 1 := by
  have hc' : c ≠ 1 := fun he => hu (by simp [rest,he])
  have hn : hat d u ≠ 0 := right_ne_zero_of_mul hu
  have he := equal_weights hc hc' hd hw hn
  rw [← he]
  have h1 := (two_degrees ht hs hn he).resolve_right (fun e => hu (by simp [rest,e]))
  exact ⟨h1,h1⟩

theorem no_extra {d : H → ℂ} {r t : H} (ht : t ≠ 0) (hd : confined d r t)
    (hs : spectrum d t) {c : ℝ} (hc : 0 < c) (hw : confined (walk c 6 d) r t)
    {b : H} (hb : b ∈ side r t) (hz : d b = 0) (hy : walk c 6 d b = 0)
    (s : H) (hn : walk c 6 d s = 0) : d s = 0 := by
  by_cases hsi : s ∈ side r t
  · by_contra hne
    have hx : (∑ u, (W s u:ℂ) * rest c d u) ≠ 0 := by
      rw [rest_eval,hn,zero_sub]
      have hh : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hh) hne))
    obtain ⟨u,_,hu⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨h1,h2⟩ := rest_mode ht hd hs hc hw (right_ne_zero_of_mul hu)
    have he : (W b u:ℂ) * (∑ v, (W s v:ℂ) * rest c d v) =
        (W s u:ℂ) * (∑ v, (W b v:ℂ) * rest c d v) := by
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : rest c d v = 0
      · simp [hv]
      obtain ⟨h3,h4⟩ := rest_mode ht hd hs hc hw hv
      rw [← mul_assoc,relative ht h1 h2 h3 h4 hsi hb,mul_assoc]
    rw [rest_eval c d b,hy,hz,mul_zero,sub_zero,mul_zero,mul_zero] at he
    exact mul_ne_zero (by rcases AegisOmega.Transfer.sign_cases b u with h|h <;>simp [h]) hx he
  · exact hd _ hsi

end AegisOmega.Transfer.Small
