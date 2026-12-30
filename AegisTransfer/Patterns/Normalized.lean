/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Contrasts

/-! Conditioning removes the success probability. Cross-multiplication gives
a polynomial of degree at most eight, including an arbitrary finite reference. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 390000
set_option maxRecDepth 22000

namespace Contrast
open Polynomial Matrix
open scoped ComplexOrder

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem trace_same (b : Bool) (c : ℝ) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) :
    (reading b M ρ c).trace = (reading false M ρ c).trace := by
  cases b
  · rfl
  · unfold Matrix.trace
    exact sum_congr rfl fun i _ => receive_same M c _ i.1 i.2 i.2

theorem survives {M : Finset H} (hm : Separates M) (b : Bool)
    {ρ : Matrix (L × D) (L × D) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : (reading b M ρ c).trace ≠ 0 := by
  rw [trace_same]
  have pos : (reading false M ρ c).PosSemidef :=
    receive_positive false M hc.le hc1 (hp.mul_mul_conjTranspose_same _)
  intro h
  have hz := pos.trace_eq_zero_iff.mp h
  have he : reading false M ρ c = reading false M ((0:ℂ) • ρ) c := by
    rw [hz,reading,receive_scale,zero_smul]
  have ho : ρ = (0:ℂ) • ρ := injective_false hm hc.ne' he
  rw [zero_smul] at ho
  rw [ho,trace_zero] at ht
  exact zero_ne_one ht

theorem projective {I : Type*} [Fintype I] {Y Z : Matrix I I ℂ}
    (hy : Y.trace ≠ 0) (hz : Z.trace ≠ 0) (hn : normalized Y = normalized Z)
    (a d : I) : Z.trace * Y a d = Y.trace * Z a d := by
  have h := congrArg (fun X : Matrix I I ℂ => X a d) hn
  simp only [normalized,Matrix.smul_apply,smul_eq_mul] at h
  calc
    _ = (Y.trace * Z.trace) * (Y.trace⁻¹ * Y a d) := by field_simp
    _ = _ := by rw [h];field_simp

theorem cross_nine {M : Finset H} (hm : Separates M)
    {ρ σ : Matrix (L × D) (L × D) ℂ} (ht : ρ.trace = 1) (ht' : σ.trace = 1)
    (b : Bool) {S : Finset ℝ} (hs : 9 ≤ S.card) (hn : (reading b M ρ 1).trace ≠ 0)
    (he : ∀ c ∈ S, ∀ a d, (reading b M σ c).trace * reading b M ρ c a d =
        (reading b M ρ c).trace * reading b M σ c a d) : ρ = σ := by
  have pol (a d : H × D) : mass b M σ * entry b M ρ a d = mass b M ρ * entry b M σ a d := by
    refine agree (n:=8) hs (natDegree_mul_le.trans (Nat.add_le_add
      (mass_degree _ _ _) (entry_degree _ _ _ _ _))) (natDegree_mul_le.trans (Nat.add_le_add
      (mass_degree _ _ _) (entry_degree _ _ _ _ _))) ?_
    intro c h
    rw [eval_mul,eval_mul,entry_eq,entry_eq,mass_eq,mass_eq]
    exact he c h a d
  have h1 : (reading b M σ 1).trace • ρ = (reading b M ρ 1).trace • σ := by
    apply injective_false hm (one_ne_zero : (1:ℝ) ≠ 0)
    dsimp only [reading]
    rw [receive_scale,receive_scale]
    ext a d : 1
    have hv := congrArg (fun p : ℂ[X] => p.eval ((1:ℝ):ℂ)) (pol a d)
    rw [eval_mul,eval_mul,entry_eq,entry_eq,mass_eq,mass_eq,at_one b M σ,at_one b M ρ] at hv
    simp only [Matrix.smul_apply,smul_eq_mul]
    rw [← trace_same b,← trace_same b] at hv
    exact hv
  have h2 := congrArg Matrix.trace h1
  rw [trace_smul,trace_smul,ht,ht',smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h2
  rw [h2] at h1
  exact smul_right_injective _ hn h1

theorem normalized_nine {M : Finset H} (hm : Separates M)
    {ρ σ : Matrix (L × D) (L × D) ℂ}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hp' : σ.PosSemidef) (ht' : σ.trace = 1)
    (b : Bool) {S : Finset ℝ} (hs : 9 ≤ S.card) (hc : ∀ c ∈ S, 0 < c ∧ c ≤ 1)
    (he : ∀ c ∈ S, normalized (reading b M ρ c) = normalized (reading b M σ c)) :
    ρ = σ := by
  apply cross_nine hm ht ht' b hs (survives hm b hp ht zero_lt_one le_rfl)
  intro c h
  obtain ⟨h0,h1⟩ := hc c h
  exact projective (survives hm b hp ht h0 h1) (survives hm b hp' ht' h0 h1) (he c h)

end Contrast
end AegisOmega.Transfer
