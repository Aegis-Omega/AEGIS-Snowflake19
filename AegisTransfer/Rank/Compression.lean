/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.OnStates

/-! Compress the reference against a vector, including all coherences. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.RankScreen
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open PhysicalCriterion Profiles Resonance.RankFive

variable {D : Type*} [Fintype D] [DecidableEq D]
  {M : Finset H} {c : ℝ} {r k : ℕ}

theorem view_compress (M : Finset H) (c : ℝ) (X : Joint D) (v : D → ℂ) (s t : H) :
    64 * viewAt M c (solo (compress v X)) (s,()) (t,()) =
    ∑ i, ∑ j, v i * (64 * reading true M X c (s,i) (t,j)) * star (v j) := by
  unfold viewAt
  simp only [← Response.response,Matrix.mulVec,dotProduct,Response.slice,solo,
    submatrix_apply,compress_apply,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  ring

omit [DecidableEq D] in
theorem rank_small (X : Joint D) (v : D → ℂ) :
    (solo (compress v X)).rank ≤ min X.rank 19 := by
  apply (rank_submatrix_le _ Prod.fst Prod.fst).trans
  exact le_min (rank_compression _ _) ((rank_le_card_width _).trans (by decide))

theorem unscaled_for_reference (h : unscaled M c r k false) {X Y : Joint D}
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hr : min X.rank 19 ≤ r) (hk : min Y.rank 19 ≤ k)
    (he : reading true M X c = reading true M Y c) : X = Y := by
  apply ext_compress
  intro v
  apply solo_injective
  refine h _ _ ((hx.mul_mul_conjTranspose_same _).submatrix _)
    ((hy.mul_mul_conjTranspose_same _).submatrix _)
    ((rank_small X v).trans hr) ((rank_small Y v).trans hk) (by simp) ?_
  ext ⟨s,⟨⟩⟩ ⟨t,⟨⟩⟩ : 1
  apply mul_left_cancel₀ (by norm_num : (64:ℂ) ≠ 0)
  rw [view_compress,view_compress,he]

/-- A rank parameter of 19 or more removes the restriction on that input,
even if its ambient dimension is larger than 19. -/
def withRef (D : Type*) [Fintype D] [DecidableEq D] (M : Finset H) (c : ℝ) (r k : ℕ) :=
  ∀ X Y : Joint D, X.PosSemidef → Y.PosSemidef → X.trace = 1 → Y.trace = 1 →
    min X.rank 19 ≤ r → min Y.rank 19 ≤ k →
    normalized (reading true M X c) = normalized (reading true M Y c) → X = Y

theorem from_single (hm : Separates M) (hc : 0 < c) (hc1 : c ≤ 1)
    (h : onStates M c r k false) : withRef D M c r k := by
  intro X Y hx hy tx ty hr hk he
  let a := (reading true M X c).trace⁻¹
  let b := (reading true M Y c).trace⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (positive_reading M hc hc1 hx).trace_nonneg
  have hb : 0 ≤ b := inv_nonneg.mpr (positive_reading M hc hc1 hy).trace_nonneg
  have e : a • X = b • Y := by
    refine unscaled_for_reference (states_to_cone hm hc hc1 h) (hx.smul ha) (hy.smul hb)
      ((min_le_min (rank_scale _ X) le_rfl).trans hr)
      ((min_le_min (rank_scale _ Y) le_rfl).trans hk) ?_
    unfold reading
    rw [receive_scale,receive_scale]
    exact he
  have hab := congrArg Matrix.trace e
  rw [trace_smul,trace_smul,tx,ty,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hab
  rw [← hab] at e
  exact smul_right_injective _ (inv_ne_zero (survives hm true hx tx hc hc1)) e

end AegisOmega.Transfer.RankScreen
