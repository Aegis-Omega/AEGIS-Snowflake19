/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.TwentyTwo

/-! Contrast as a polynomial variable. The true degree here is at most four,
from the diameter of the selected Walsh frequencies. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 400000
set_option maxRecDepth 22000

namespace Contrast
open Polynomial Matrix
open scoped ComplexOrder

theorem agree {S : Finset ℝ} {n : ℕ} (hs : n < S.card)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (he : ∀ c ∈ S, p.eval (c:ℂ) = q.eval (c:ℂ)) : p = q := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p-q)
    (f:=fun c : ↥S => (c.val:ℂ)) (Complex.ofReal_injective.comp Subtype.val_injective)
  · intro c
    rw [eval_sub,he c.val c.property,sub_self]
  · rw [Fintype.card_coe]
    exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le hp hq)) hs

variable {D : Type*} [Fintype D] [DecidableEq D]

def reading (b : Bool) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) (c : ℝ) :=
  receive b M c (encodeJoint thin ∅ ρ)

def pulse (ρ : Matrix (L × D) (L × D) ℂ) (s t : H) (i j : D) :=
  ∑ x : L, ∑ y : L, C ((W s (thin x):ℂ) * (W t (thin y):ℂ) * ρ (x,i) (y,j) / 64) *
      X ^ gapBits thin x y

omit [Fintype D] [DecidableEq D] in
theorem pulse_degree (ρ : Matrix (L × D) (L × D) ℂ) (s t : H) (i j : D) :
    (pulse ρ s t i j).natDegree ≤ 4 := by
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  refine natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (diameter_four x y))

theorem pulse_eq (ρ : Matrix (L × D) (L × D) ℂ) (s t : H) (i j : D) (c : ℝ) :
    (pulse ρ s t i j).eval (c:ℂ) = evolve c (encodeJoint thin ∅ ρ) 6 (s,i) (t,j) := by
  rw [evolve_formula _ _ _ _ le_rfl,frame_formula]
  simp only [pulse,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,damp_entry]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

def entry (b : Bool) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) (a d : H × D) : ℂ[X] :=
  if a.1 ∈ M ∨ d.1 ∈ M then 0 else
  if b = true ∧ a.1 ≠ d.1 then C (encodeJoint thin ∅ ρ a d) * X ^ 3
  else pulse ρ a.1 d.1 a.2 d.2

theorem entry_degree (b : Bool) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) (a d : H × D) :
    (entry b M ρ a d).natDegree ≤ 4 := by
  rw [entry]
  split
  · simp
  split
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];decide)
  · exact pulse_degree _ _ _ _ _

theorem entry_eq (b : Bool) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) (a d : H × D)
    (c : ℝ) : (entry b M ρ a d).eval (c:ℂ) = reading b M ρ c a d := by
  obtain ⟨s,i⟩ := a
  obtain ⟨t,j⟩ := d
  simp only [entry,reading,receive,cut,of_apply]
  split
  · rw [eval_zero]
  cases b
  · simp [pulse_eq]
  · by_cases he : s = t
    · simp [he,secondLift,pulse_eq]
    · simp only [ne_eq,he,not_false_eq_true,and_self,↓reduceIte,eval_mul,eval_C,
        eval_pow,eval_X,secondLift,of_apply]
      exact mul_comm _ _

def mass (b : Bool) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) :=
  ∑ a, entry b M ρ a a

theorem mass_eq (b : Bool) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) (c : ℝ) :
    (mass b M ρ).eval (c:ℂ) = (reading b M ρ c).trace := by
  simp only [mass,eval_finsetSum,entry_eq,Matrix.trace,diag_apply]

theorem mass_degree (b : Bool) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) :
    (mass b M ρ).natDegree ≤ 4 :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => entry_degree _ _ _ _ _

theorem at_one (b : Bool) (M : Finset H) (ρ : Matrix (L × D) (L × D) ℂ) :
    reading b M ρ 1 = reading false M ρ 1 := by
  have hd : damp thin 1 6 ρ = ρ := by ext i j : 1; simp [damp_entry]
  cases b
  · rfl
  · unfold reading receive
    simp only [↓reduceIte,Bool.false_eq_true,evolve_formula _ _ _ 6 le_rfl,hd]
    ext i j : 1
    simp [cut,secondLift,evolve_formula _ _ _ 6 le_rfl,hd]

theorem injective_false {M : Finset H} (hm : Separates M) {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun ρ : Matrix (L × D) (L × D) ℂ => reading false M ρ c) :=
  universal_receive hm hc false (fun h => Bool.false_ne_true h |>.elim)

theorem raw_five {M : Finset H} (hm : Separates M)
    {ρ σ : Matrix (L × D) (L × D) ℂ} (b : Bool)
    {S : Finset ℝ} (hs : 5 ≤ S.card)
    (he : ∀ c ∈ S, reading b M ρ c = reading b M σ c) : ρ = σ := by
  apply injective_false hm (one_ne_zero : (1:ℝ) ≠ 0)
  change reading false M ρ 1 = reading false M σ 1
  rw [← at_one b,← at_one b]
  ext a d : 1
  have hp : entry b M ρ a d = entry b M σ a d := by
    apply agree (n:=4) hs (entry_degree _ _ _ _ _) (entry_degree _ _ _ _ _)
    intro c hc
    rw [entry_eq,entry_eq,he c hc]
  rw [← entry_eq,← entry_eq,hp]

end Contrast
end AegisOmega.Transfer
