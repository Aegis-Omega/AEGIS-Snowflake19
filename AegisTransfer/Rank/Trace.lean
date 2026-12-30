/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.Criterion

/-! The precise distinction between raw and conditional data without a reference. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.PhysicalCriterion
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {M : Finset H} {c : ℝ}

/-- In the unconditioned, reference-free experiment the trace is an extra datum. -/
def traceTest (M : Finset H) (c : ℝ) :=
  ∀ X : Single, X.trace = 0 → viewAt M c X = 0 → X = 0

theorem trace_direction (hf : ¬traceTest M c) :
    ∃ X : Single, Xᴴ = X ∧ X ≠ 0 ∧ X.trace = 0 ∧ viewAt M c X = 0 := by
  unfold traceTest at hf
  push Not at hf
  obtain ⟨X,ht,hz,hx⟩ := hf
  by_cases he : X = -Xᴴ
  · have hh : Xᴴ = -X := neg_eq_iff_eq_neg.mp he.symm
    refine ⟨Complex.I • X,?_,smul_ne_zero Complex.I_ne_zero hx,?_,?_⟩
    · rw [conjTranspose_smul,hh,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]
    · rw [trace_smul,ht,smul_zero]
    · rw [view_scale,hz,smul_zero]
  · refine ⟨X - (-1:ℂ) • Xᴴ,?_,?_,?_,?_⟩
    · simp [add_comm]
    · simpa using sub_ne_zero.mpr he
    · rw [trace_sub,trace_smul,trace_conjTranspose,ht,star_zero,smul_zero,sub_zero]
    · rw [view_sub,view_scale,view_star,hz,conjTranspose_zero,smul_zero,sub_zero]

theorem raw_iff (M : Finset H) (c : ℝ) :
    (¬Collision thin true M c) ↔ traceTest M c := by
  constructor
  · intro hn
    by_contra hf
    obtain ⟨X,hx,hne,ht,hz⟩ := trace_direction hf
    have h₁ := norm_state (blend_positive X) (blend_trace X)
    have h₂ := norm_state (blend_positive (-X)) (blend_trace (-X))
    have same : (blend X).trace = (blend (-X)).trace := by
      rw [← sub_eq_zero,← trace_sub,blend_sub hx,trace_smul,ht,smul_zero]
    have hd : blend X ≠ blend (-X) :=
      sub_ne_zero.mp (by rw [blend_sub hx];exact smul_ne_zero (by norm_num) hne)
    apply hn
    refine ⟨normalized (blend X),normalized (blend (-X)),h₁.1,h₂.1,h₁.2,h₂.2,?_,?_⟩
    · unfold normalized
      rw [← same]
      exact (smul_right_injective _ (inv_ne_zero (blend_trace X))).ne hd
    · have eq : viewAt M c (blend X) = viewAt M c (blend (-X)) := by
        rw [← sub_eq_zero,← view_sub,blend_sub hx,view_scale,hz,smul_zero]
      unfold normalized
      rw [← same,receive_scale,receive_scale]
      exact congrArg (fun Y => (blend X).trace⁻¹ • Y) eq
  · rintro h ⟨X,Y,_,_,hx,hy,hne,he⟩
    exact hne (sub_eq_zero.mp (h (X-Y) (by rw [trace_sub,hx,hy,sub_self])
      ((view_sub _ _ _ _).trans (sub_eq_zero.mpr he))))

def snapshot (X : Single) (s t : H) := encodeJoint thin ∅ X (s,()) (t,())

theorem mass_snapshot (X : Single) : ∑ s, snapshot X s s = X.trace := by
  have ht := lift_trace _ (extend_iso _ (frame_iso thin_injective) Unit) X
  simpa only [snapshot,encodeJoint,Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,
    Fintype.sum_unique] using ht

theorem visible_zero (M : Finset H) {c : ℝ} (hc : c ≠ 0) (X : Single) :
    viewAt M c X = 0 ↔ Quiet M (snapshot X) ∧
      ∀ s ∉ M, walk c 6 (fun t => snapshot X t t) s = 0 := by
  have point (s t : H) (hs : s ∉ M) (ht : t ∉ M) :
      viewAt M c X (s,()) (t,()) = if s = t then walk c 6 (fun u => snapshot X u u) s
        else (c:ℂ)^3 * snapshot X s t := by
    simp only [viewAt,reading,receive,cut,of_apply,hs,ht,↓reduceIte,or_self,secondLift]
    split
    · next h => subst t; exact walk_diagonal _ _ _ _ _ _
    · rfl
  constructor
  · intro h
    constructor
    · intro s hs t ht hst
      have hh := point s t hs ht
      rw [h,Matrix.zero_apply,ite_eq_right hst] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc))
    · intro s hs
      have hh := point s s hs hs
      rw [h,Matrix.zero_apply,ite_eq_left rfl] at hh
      exact hh.symm
  · rintro ⟨hq,hd⟩
    ext ⟨s,⟨⟩⟩ ⟨t,⟨⟩⟩ : 1
    by_cases h : s ∈ M ∨ t ∈ M
    · simp [viewAt,reading,receive,cut,h]
    obtain ⟨hs,ht⟩ := not_or.mp h
    rw [point _ _ hs ht,Matrix.zero_apply]
    split
    · exact hd s hs
    · next hn => rw [hq s hs t ht hn,mul_zero]

end AegisOmega.Transfer.PhysicalCriterion
