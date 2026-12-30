/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Shared

/-! Fourier coefficients on the complex cube, for the actual six-step walk. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


def hat (z : H → ℂ) (u : H) := ∑ s, (W s u:ℂ) * z s

theorem char_gram (a b : H) :
    (∑ s : H, (W s a:ℂ) * (W s b:ℂ)) = if a = b then 64 else 0 := by
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,W_gram]
  split <;> simp

theorem invert (z : H → ℂ) (s : H) : ∑ u, (W s u:ℂ) * hat z u = 64 * z s := by
  simp only [hat,mul_sum,← mul_assoc]
  rw [sum_comm]
  have he (i : H) : ∑ t, (W s t:ℂ) * (W i t:ℂ) = if s = i then 64 else 0 := by
    simp_rw [W_symm s,W_symm i]
    exact char_gram s i
  simp only [← sum_mul,he]
  simp [ite_mul]

theorem hat_wave (v : L → ℂ) (u : H) :
    hat (wave v) u = ∑ x, if u = thin x then 64 * v x else 0 := by
  simp only [hat,wave,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,char_gram,ite_mul,zero_mul]

theorem read_label (v : L → ℂ) (x : L) :
    hat (wave v) (thin x) = 64 * v x := by
  simp [hat_wave,thin_injective.eq_iff]

theorem hat_label {f : H → ℂ} (hf : Word f) {u : H} (hu : hat f u ≠ 0) :
    ∃ x, u = thin x := by
  by_contra! h
  obtain ⟨v,rfl⟩ := hf
  exact hu (by simp [hat_wave,h])

theorem step (c : ℝ) (k : ℕ) (z : H → ℂ) (u : H) :
    hat (walk c (k+1) z) u =
      ((((1+c)/2:ℝ):ℂ) + (((1-c)/2:ℝ):ℂ) * W (unitBit k) u) * hat (walk c k z) u := by
  let f := walk c k z
  have h : ∑ s, (W s u:ℂ) * f (mix (unitBit k) s) = (W (unitBit k) u:ℂ) * hat f u := by
    rw [← Equiv.sum_comp (translate (unitBit k)) (fun s => (W s u:ℂ) * f (mix (unitBit k) s))]
    change ∑ s, (W (mix (unitBit k) s) u:ℂ) * f (mix (unitBit k) (mix (unitBit k) s)) = _
    simp only [mix_W,Complex.ofReal_mul,mix_cancel,hat,mul_sum,mul_assoc]
  rw [add_mul, mul_assoc (((1-c)/2:ℝ):ℂ),← h]
  simp only [hat,walk,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by dsimp [f];ring

theorem walk_hat (c : ℝ) (z : H → ℂ) (u : H) :
    hat (walk c 6 z) u = (c:ℂ)^weight u * hat z u := by
  suffices e : ∀ k ≤ 6, hat (walk c k z) u = (c:ℂ)^counted k u * hat z u from e 6 le_rfl
  intro k hk
  induction k with
  | zero => rw [walk,show counted 0 u = 0 from rfl,pow_zero,one_mul]
  | succ k ih =>
    rw [step,ih (by omega),← mul_assoc,add_mul]
    have h := factor_step c k (by omega) u 0
    simp only [mix_zero,W_zero,Complex.ofReal_one,mul_one] at h
    rw [h]

end AegisOmega.Transfer.Small
