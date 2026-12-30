/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.ExponentRange

/-! Diagonal expansion of the original 361 by 361 determinant. There is no
enumeration of permutations or functions in this proof. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.Response
open Finset Matrix Polynomial
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

def bandTerm (v : L → H) (f : Col → H) : ℤ[X] :=
  (Matrix.of fun i => component v i (f i)).det

theorem det_expand {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ]
    (M : Matrix ι ι ℤ[X]) (g : ι → μ → ι → ℤ[X]) (he : ∀ i, M i = ∑ h, g i h)
    (T : (ι → μ) → ℤ[X]) (ht : ∀ f, T f = (Matrix.of fun i => g i (f i)).det) :
    M.det = ∑ f, T f := by
  let F := (detRowAlternating (n:=ι) (R:=ℤ[X])).toMultilinearMap
  have e : M = Matrix.of (fun i => ∑ h, g i h) := funext he
  rw [e]
  exact (F.map_sum (α:=fun _ => μ) g).trans (sum_congr rfl fun f _ => (ht f).symm)

theorem split_rows (v : L → H) : cert v = ∑ f, bandTerm v f :=
  det_expand (minor v) (component v) (component_sum v) (bandTerm v) (fun _ => rfl)

theorem factor_term (v : L → H) (f : Col → H) :
    bandTerm v f =
      C ((∏ i, waveSign v i (f i)) * (bandTable v f).det) *
        X ^ (∑ i, exponent i (f i)) := by
  let t : Col → ℤ[X] := fun i => C (waveSign v i (f i)) * X ^ exponent i (f i)
  have eq : bandTerm v f = (∏ i, t i) * (C.mapMatrix (bandTable v f)).det := by
    exact det_mul_column t (C.mapMatrix (bandTable v f))
  rw [eq,← RingHom.map_det, map_mul,map_prod]
  dsimp only [t]
  rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  ring

theorem reduce_term (v : L → H) (f : Col → H) :
    ∃ q : ℤ[X], q.natDegree ≤ 42 ∧ bandTerm v f = X^30 * q := by
  rw [factor_term]
  by_cases h : (bandTable v f).det = 0
  · exact ⟨0,by simp,by simp [h]⟩
  obtain ⟨lo,hi⟩ := surviving h
  let k := ∑ i, exponent i (f i)
  let b := (∏ i, waveSign v i (f i)) * (bandTable v f).det
  refine ⟨C b * X^(k-30), (natDegree_C_mul_le _ _).trans ?_,?_⟩
  · rw [natDegree_X_pow]
    exact Nat.sub_le_iff_le_add.mpr hi
  · rw [mul_left_comm,← pow_add, Nat.add_sub_of_le (show 30 ≤ k from lo)]

theorem reduce_minor (v : L → H) :
    ∃ q : ℤ[X], q.natDegree ≤ 42 ∧ cert v = X^30 * q := by
  classical
  choose q hq eq using reduce_term v
  refine ⟨∑ f, q f, natDegree_sum_le_of_forall_le _ _ (fun f _ => hq f), ?_⟩
  rw [split_rows,Finset.mul_sum]
  exact sum_congr rfl fun f _ => eq f

end AegisOmega.Transfer.Response

