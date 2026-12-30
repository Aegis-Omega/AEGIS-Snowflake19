/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Selection

/-! A square certificate polynomial. The off-diagonal factors c³ can be
cancelled before taking the determinant. Only 19 rows retain a dependence on c. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 680000
set_option maxRecDepth 22000

namespace Response
open Matrix Polynomial
open scoped ComplexOrder

def minor (v : L → H) : Matrix Col Col ℤ[X] := Matrix.of fun i x =>
  C (signs v i.1 x.1 * signs v i.2 x.2) *
    X ^ (if i.1 = i.2 then gapBits thin x.1 x.2 else 0)

def cert (v : L → H) := (minor v).det

/-- Prove the determinant identity with an abstract finite index. Instantiating
it only after the ring and Kronecker rewrites avoids reducing a concrete
permutation space during kernel comparison. -/
theorem det_at_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix (ι × ι) (ι × ι) ℤ[X]) (A : Matrix ι ι ℤ)
    (eq : P.map (evalRingHom (1:ℤ)) = kroneckerMap (fun x y => x*y) A A)
    {n : ℕ} (hn : Fintype.card ι + Fintype.card ι = n) :
    P.det.eval 1 = A.det ^ n := by
  change (evalRingHom (1:ℤ)) P.det = _
  rw [RingHom.map_det,RingHom.mapMatrix_apply,eq,det_kronecker,← pow_add,hn]

theorem at_one_int (v : L → H) : (cert v).eval 1 = (signs v).det ^ 38 := by
  refine det_at_one (minor v) (signs v) ?_ (by decide)
  ext ⟨i,j⟩ ⟨x,y⟩ : 1
  by_cases he : i = j <;> simp [minor,kroneckerMap_apply,he]

theorem degree_bound (v : L → H) : (cert v).natDegree ≤ 76 := by
  let d : Col → ℕ := fun i => if i.1 = i.2 then 4 else 0
  have h (i j : Col) : (minor v i j).natDegree ≤ d i := by
    rw [minor,of_apply]
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    dsimp only [d]
    split
    · exact diameter_four _ _
    · exact le_rfl
  rw [cert,det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ =>
    (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (sum_le_sum (fun i _ => h (σ i) i)).trans ?_
  rw [Equiv.sum_comp σ d, Fintype.sum_prod_type]
  simp [d,show Fintype.card L = 19 by decide]

theorem row_rel {M : Finset H} {v : L → H} (hv : ∀ i, v i ∉ M) (hi : Function.Injective v)
    (c : ℝ) (i j : L) (x : Col) :
    matrix M c (v i,v j) x =
    (if i = j then 1 else (c:ℂ)^3) * (aeval (c:ℂ)) (minor v (i,j) x) := by
  obtain ⟨x,y⟩ := x
  rw [coefficient]
  by_cases e : i = j
  · subst j
    simp [minor,signs,hv,← wint_real]
  · simp [minor,signs,hv,e,hi.ne e,← wint_real,mul_comm]

theorem good_minor {M : Finset H} {v : L → H} (hv : ∀ i, v i ∉ M) (hi : Function.Injective v)
    {c : ℝ} (hc : c ≠ 0) (h : (aeval (c:ℂ)) (cert v) ≠ 0) :
    (aeval (c:ℂ)) (test M) ≠ 0 := by
  rw [nonsingular]
  rw [cert,AlgHom.map_det] at h
  intro a b he
  apply Matrix.mulVec_injective_of_det_ne_zero h
  funext ⟨i,j⟩
  have e := congrFun he (v i,v j)
  have hn : (if i = j then (1:ℂ) else (c:ℂ)^3) ≠ 0 := by
    split
    · exact one_ne_zero
    · exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc)
  apply mul_left_cancel₀ hn
  simp only [mulVec,dotProduct,row_rel hv hi,mul_assoc,← Finset.mul_sum] at e
  exact e

end Response
end AegisOmega.Transfer

