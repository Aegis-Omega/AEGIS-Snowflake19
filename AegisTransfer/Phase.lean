/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Coherent

/-! Sharpness for states. A real null vector can hide a relative phase in
a pair of trace-one positive operators. All real frames see equal diagonals. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1100000

def ket (v : L → ℝ) (j : L) : Matrix L Unit ℂ :=
  Matrix.of fun x _ => (v x : ℂ) + if x = j then Complex.I else 0

def mass (v : L → ℝ) (j : L) : ℝ := ∑ x, Complex.normSq (ket v j x ())

def pure (v : L → ℝ) (j : L) : Matrix L L ℂ :=
  (mass v j)⁻¹ • (ket v j * (ket v j)ᴴ)

theorem mass_pos (v : L → ℝ) (j : L) : 0 < mass v j := by
  refine sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨j,mem_univ _,Complex.normSq_pos.mpr ?_⟩
  intro h
  simpa [ket] using congrArg Complex.im h

theorem pure_state (v : L → ℝ) (j : L) :
    (pure v j).PosSemidef ∧ (pure v j).trace = 1 := by
  constructor
  · exact (posSemidef_self_mul_conjTranspose _).smul (inv_nonneg.mpr (mass_pos v j).le)
  · have h : (ket v j * (ket v j)ᴴ).trace = (mass v j:ℂ) := by
      simp [Matrix.trace, mass, Matrix.mul_apply, Complex.normSq_eq_conj_mul_self,
        mul_comm]
    rw [pure, trace_smul, h, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀]
    exact_mod_cast (mass_pos v j).ne'

theorem pure_ne {v : L → ℝ} {x j : L} (hx : v x ≠ 0) (hne : x ≠ j) :
    pure v j ≠ (pure v j)ᵀ := by
  intro eq
  have h := congrArg Complex.im (congrArg (fun X : Matrix L L ℂ => X x j) eq)
  simp [pure, ket, Matrix.mul_apply, hne, Complex.real_smul, Complex.mul_im] at h
  have hz := inv_pos.mpr (mass_pos v j)
  apply hx
  apply (mul_eq_zero.mp (show (mass v j)⁻¹ * v x = 0 by linarith)).resolve_left hz.ne'

theorem real_lift_transpose {I : Type*} (A : Matrix I L ℂ) (ha : Aᴴ = Aᵀ)
    (ρ : Matrix L L ℂ) : liftOp A ρᵀ = (liftOp A ρ)ᵀ := by
  rw [liftOp, liftOp, ha, transpose_mul, transpose_transpose, transpose_mul, Matrix.mul_assoc]

theorem invisible (e : L → H) (M : Finset H) (v : L → ℝ)
    (hv : ∀ s ∉ M, band e v s = 0) (j : L) :
    (frame e M * ket v j)ᴴ = -(frame e M * ket v j)ᵀ := by
  ext u s : 1
  rw [conjTranspose_apply,Matrix.neg_apply,transpose_apply,Complex.star_def]
  have h0 : ((frame e M * ket v j) s u).re = 0 := by
    by_cases hs : s ∈ M
    · simp [Matrix.mul_apply,frame,coef,hs]
    · rw [Matrix.mul_apply, Complex.re_sum, ← show band e v s / 8 = 0 by rw [hv s hs,zero_div],
        band,Finset.sum_div]
      refine sum_congr rfl fun x _ => ?_
      simp only [frame,of_apply,coef,hs,↓reduceIte,ket,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,apply_ite Complex.re,
        Complex.I_re,Complex.zero_re,ite_self]
      ring
  apply Complex.ext <;> simp [h0]

theorem hidden {e : L → H} {M : Finset H} {v : L → ℝ}
    (hv : ∀ s ∉ M, band e v s = 0) (j : L) :
    liftOp (frame e M) (pure v j)ᵀ = liftOp (frame e M) (pure v j) := by
  rw [real_lift_transpose _ (real_frame e M)]
  have h : liftOp (frame e M) (pure v j) =
      (mass v j)⁻¹ • ((frame e M * ket v j) * (frame e M * ket v j)ᴴ) := by
    simp only [liftOp,pure,Matrix.mul_smul, Matrix.smul_mul,conjTranspose_mul,Matrix.mul_assoc]
  rw [h, invisible e M v hv j, transpose_smul, transpose_mul,
      transpose_neg, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg]

/-- For every choice of 19 different Walsh columns, 16 erasures can hide even
a pair of distinct states. Their unmasked probabilities also agree for every
real measurement matrix, irrespective of the number of measurement rows. -/
theorem coherence_threshold.{u} {e : L → H} (he : Function.Injective e) :
    ∃ (M : Finset H) (ρ σ : Matrix L L ℂ), M.card = 16 ∧
      ρ.PosSemidef ∧ σ.PosSemidef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧ ρ ≠ σ ∧
      liftOp (frame e M) ρ = liftOp (frame e M) σ ∧
      ∀ (I : Type u) (A : Matrix I L ℂ), Aᴴ = Aᵀ →
        (liftOp A ρ).diag = (liftOp A σ).diag := by
  obtain ⟨v,hv,hs⟩ := obstruction_16 he
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
  have hne : ∃ j : L, j ≠ x := (by decide : ∀ y : L, ∃ j : L, j ≠ y) x
  obtain ⟨j,hj⟩ := hne
  obtain ⟨hp,ht⟩ := pure_state v j
  refine ⟨_,pure v j,(pure v j)ᵀ,hs,hp,hp.transpose,ht,?_,pure_ne hx hj.symm,?_,?_⟩
  · rw [trace_transpose,ht]
  · exact (hidden (e := e) (fun s h => by simpa [nonzeroMasks] using h) j).symm
  · intro I A h
    rw [real_lift_transpose _ h,diag_transpose]

end AegisOmega.Transfer
