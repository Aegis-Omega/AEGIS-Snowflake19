/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Channels

/-! Sharpness in dimension 19 with no external reference (the Unit factor).
The same 16 erased positions work for both lifts. The pair of states may
depend on the contrast and the choice of lift. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1200000

def solo (ρ : Matrix L L ℂ) : Matrix (L × Unit) (L × Unit) ℂ :=
  ρ.submatrix Prod.fst Prod.fst

theorem solo_state {ρ : Matrix L L ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (solo ρ).PosSemidef ∧ (solo ρ).trace = 1 := by
  refine ⟨hp.submatrix _,?_⟩
  simpa [Matrix.trace,Fintype.sum_prod_type,solo] using ht

theorem solo_injective : Function.Injective solo := by
  intro ρ σ he
  ext i j : 1
  exact congrArg (fun X : Matrix (L × Unit) (L × Unit) ℂ => X (i,()) (j,())) he

theorem solo_frame (e : L → H) (M : Finset H) (ρ : Matrix L L ℂ)
    (s t : H) (i j : Unit) :
    encodeJoint e M (solo ρ) (s,i) (t,j) = liftOp (frame e M) ρ s t := by
  simp [encodeJoint,liftOp,Matrix.mul_apply,Fintype.sum_prod_type,extendBy,
    solo]

theorem switched_diagonal (e : L → H) (ρ : Matrix L L ℂ) (c : ℝ) (k : ℕ)
    (s : H) (i j : Unit) :
    evolve c (encodeJoint e ∅ (solo ρᵀ)) k (s,i) (s,j) =
    evolve c (encodeJoint e ∅ (solo ρ)) k (s,i) (s,j) := by
  rw [walk_diagonal,walk_diagonal]
  congr 2
  funext t
  rw [solo_frame,solo_frame,real_lift_transpose _ (real_frame _ _),transpose_apply]

theorem passive_failure (e : L → H) {M : Finset H} {v : L → ℝ}
    (hv : ∀ s ∉ M, band e v s = 0) (j : L) (c : ℝ) :
    receive true M c (encodeJoint e ∅ (solo (pure v j)ᵀ)) =
    receive true M c (encodeJoint e ∅ (solo (pure v j))) := by
  have h : encodeJoint e M (solo (pure v j)ᵀ) = encodeJoint e M (solo (pure v j)) := by
    ext ⟨s,i⟩ ⟨t,l⟩ : 1
    rw [solo_frame,solo_frame,hidden hv]
  rw [← mask_frame e M,← mask_frame e M] at h
  ext ⟨s,i⟩ ⟨t,l⟩ : 1
  by_cases hs : s = t
  · subst t
    simp only [receive,cut,of_apply,↓reduceIte,secondLift,switched_diagonal]
  · have hst := congrArg (fun X : Matrix (H × Unit) (H × Unit) ℂ => X (s,i) (t,l)) h
    by_cases he : s ∈ M ∨ t ∈ M
    · simp [receive,cut,he]
    · simp only [cut,of_apply,he,↓reduceIte] at hst
      simp only [receive,cut,of_apply,secondLift,hs,he,↓reduceIte,hst]

def precomp (e : L → H) (j : L) (c : ℝ) (v : L → ℝ) (x : L) :=
  v x / c^gapBits e x j

theorem gap_symmetric (e : L → H) (x y : L) : gapBits e x y = gapBits e y x :=
  congrArg weight (mix_comm _ _)

theorem pure_difference (v : L → ℝ) (j x y : L) :
    pure v j x y - pure v j y x =
      ((mass v j:ℂ))⁻¹ * (2 * Complex.I *
        ((if x = j then (v y:ℂ) else 0) - (if y = j then (v x:ℂ) else 0))) := by
  simp only [pure,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Matrix.mul_apply,
    Fintype.sum_unique,ket,of_apply,conjTranspose_apply,Complex.star_def]
  split_ifs <;> simp only [map_add,Complex.conj_ofReal,Complex.conj_I,map_zero] <;> ring

theorem phase_scaling (e : L → H) (j : L) {c : ℝ} (hc : c ≠ 0) (v : L → ℝ) :
    let w := precomp e j c v
    damp e c 6 (solo (pure w j)) - damp e c 6 (solo (pure w j)ᵀ) =
      ((mass v j:ℂ) / (mass w j:ℂ)) • (solo (pure v j) - solo (pure v j)ᵀ) := by
  intro w
  have he (x : L) : (c:ℂ)^gapBits e x j * (w x:ℂ) = (v x:ℂ) := by
    exact_mod_cast mul_div_cancel₀ (v x) (pow_ne_zero (gapBits e x j) hc)
  have hm : (mass v j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos v j).ne'
  ext ⟨x,i⟩ ⟨y,l⟩ : 1
  simp only [Matrix.sub_apply,damp_entry,Matrix.smul_apply,smul_eq_mul,solo,
    submatrix_apply,transpose_apply,← mul_sub]
  rw [pure_difference,pure_difference]
  have hw : (c:ℂ)^gapBits e x y *
      ((if x = j then (w y:ℂ) else 0) - (if y = j then (w x:ℂ) else 0)) =
      (if x = j then (v y:ℂ) else 0) - (if y = j then (v x:ℂ) else 0) := by
    rw [mul_sub,mul_ite,mul_ite,mul_zero]
    congr 1
    · split
      · subst x; rw [gap_symmetric,he]
      · rfl
    · split
      · subst y; rw [he]
      · rfl
  rw [← hw]
  field_simp [hm]

end AegisOmega.Transfer
