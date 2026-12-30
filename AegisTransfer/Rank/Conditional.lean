/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.PositivePair

/-! Scalar trace-one testing after conditioning is already complete. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.PhysicalCriterion
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {M : Finset H} {c : ℝ}

/-- Injection after division by the surviving trace on physical inputs. -/
def conditioned (M : Finset H) (c : ℝ) :=
  ∀ A B : Single, A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    normalized (reading true M A c) = normalized (reading true M B c) → A = B

theorem norm_state {I : Type*} [Fintype I] {A : Matrix I I ℂ}
    (hp : A.PosSemidef) (ha : A.trace ≠ 0) :
    (normalized A).PosSemidef ∧ (normalized A).trace = 1 := by
  refine ⟨hp.smul (inv_nonneg.mpr hp.trace_nonneg),?_⟩
  exact (trace_smul _ _).trans (inv_mul_cancel₀ ha)

theorem norm_ray {I : Type*} [Fintype I] (A : Matrix I I ℂ) {z : ℂ} (hz : z ≠ 0) :
    normalized (z • A) = normalized A := by
  unfold normalized
  rw [trace_smul,smul_eq_mul,smul_smul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ hz,mul_one]

theorem same_conditioned {A B : Single} (ha : A.trace ≠ 0) (hb : B.trace ≠ 0)
    (h : viewAt M c A = viewAt M c B) :
    normalized (viewAt M c (normalized A)) = normalized (viewAt M c (normalized B)) := by
  have hh (X : Single) (hx : X.trace ≠ 0) :
      normalized (viewAt M c (normalized X)) = normalized (viewAt M c X) :=
    (congrArg normalized (view_scale M c X.trace⁻¹ X)).trans (norm_ray _ (inv_ne_zero hx))
  rw [hh A ha,hh B hb,h]

theorem conditioned_iff (hm : Separates M) (hc : 0 < c) (hc1 : c ≤ 1) :
    conditioned M c ↔ Regular M c := by
  constructor
  · intro hi
    by_contra hn
    obtain ⟨A,B,hp,hq,ha,hb,hne,he⟩ := pair hn
    obtain ⟨hA,tA⟩ := norm_state hp ha
    obtain ⟨hB,tB⟩ := norm_state hq hb
    have ee := hi _ _ hA hB tA tB (same_conditioned ha hb he)
    have ht := survives hm true hA tA hc hc1
    change (viewAt M c (A.trace⁻¹ • A)).trace ≠ 0 at ht
    rw [view_scale,trace_smul,smul_eq_mul] at ht
    have hz := (mul_ne_zero_iff.mp ht).2
    have hh := congrArg (fun X => (viewAt M c X).trace) ee
    change (viewAt M c (A.trace⁻¹ • A)).trace = (viewAt M c (B.trace⁻¹ • B)).trace at hh
    rw [view_scale,view_scale,trace_smul,trace_smul,← he,smul_eq_mul,smul_eq_mul] at hh
    have heq := mul_right_cancel₀ hz hh
    unfold normalized at ee
    rw [← heq] at ee
    exact hne (smul_right_injective _ (inv_ne_zero ha) ee)
  · intro hr A B _ hq ht hu he
    exact (recover_regular hm hc hc1 true (fun _ => hr) hq hu).2.2.2.2 A ht he

end AegisOmega.Transfer.PhysicalCriterion
