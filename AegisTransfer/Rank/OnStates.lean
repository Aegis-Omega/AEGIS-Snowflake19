/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.BuildPair

/-! Move both rank bounds to trace-one states without losing the signed criterion. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.RankScreen
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open PhysicalCriterion Profiles Resonance.RankFive

variable {M P : Finset H} {w : H → H → ℂ} {c : ℝ} {r k : ℕ}

def onStates (M : Finset H) (c : ℝ) (r k : ℕ) (raw : Bool) :=
  ∀ A B : Single, A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    A.rank ≤ r → B.rank ≤ k →
    (if raw then viewAt M c A = viewAt M c B
      else normalized (viewAt M c A) = normalized (viewAt M c B)) → A = B

theorem rank_scale {I : Type*} [Fintype I] [DecidableEq I] (z : ℂ) (X : Matrix I I ℂ) :
    (z • X).rank ≤ X.rank := by
  have h : z • X = (z • (1 : Matrix I I ℂ)) * X := by rw [Matrix.smul_mul,one_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

theorem positive_reading (M : Finset H) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {D : Type*} [Fintype D] [DecidableEq D] {X : Joint D} (h : X.PosSemidef) :
    (reading true M X c).PosSemidef :=
  receive_positive true M hc.le hc1 (h.mul_mul_conjTranspose_same _)

theorem impossible (hm : Separates M) (hc : 0 < c) (hc1 : c ≤ 1)
    {A : Single} (ha : A.PosSemidef) (hn : viewAt M c A = 0) : A = 0 := by
  by_contra hne
  obtain ⟨hp,ht⟩ := norm_state ha (mt ha.trace_eq_zero_iff.mp hne)
  have h := survives hm true hp ht hc hc1
  change (viewAt M c (A.trace⁻¹ • A)).trace ≠ 0 at h
  rw [view_scale,hn,smul_zero,trace_zero] at h
  exact h rfl

theorem states_to_cone (hm : Separates M) (hc : 0 < c) (hc1 : c ≤ 1) {raw : Bool}
    (h : onStates M c r k raw) : unscaled M c r k raw := by
  intro A B ha hb hr hk ht he
  by_cases hz : viewAt M c A = 0
  · exact (impossible hm hc hc1 ha hz).trans (impossible hm hc hc1 hb (he.symm.trans hz)).symm
  have ta : A.trace ≠ 0 := by
    intro t
    apply hz
    rw [ha.trace_eq_zero_iff.mp t]
    simpa only [zero_smul] using view_scale M c 0 A
  have tb : B.trace ≠ 0 := by
    intro t
    apply hz
    rw [he,hb.trace_eq_zero_iff.mp t]
    simpa only [zero_smul] using view_scale M c 0 B
  obtain ⟨hp,hs⟩ := norm_state ha ta
  obtain ⟨hq,hu⟩ := norm_state hb tb
  have eq : normalized A = normalized B := by
    apply h _ _ hp hq hs hu ((rank_scale _ A).trans hr) ((rank_scale _ B).trans hk)
    split
    · next e => unfold normalized; rw [view_scale,view_scale,he,ht e]
    · exact same_conditioned ta tb he
  unfold normalized at eq
  have hh := congrArg (viewAt M c) eq
  rw [view_scale,view_scale,← he] at hh
  have inv := smul_left_injective _ hz hh
  rw [← inv] at eq
  exact smul_right_injective _ (inv_ne_zero ta) eq

theorem from_cone (hm : Separates M) (hc : 0 < c) (hc1 : c ≤ 1) {raw : Bool}
    (h : unscaled M c r k raw) : onStates M c r k raw := by
  intro A B ha hb ta tb hr hk he
  cases raw
  · change normalized (viewAt M c A) = normalized (viewAt M c B) at he
    let x := (viewAt M c A).trace⁻¹
    let y := (viewAt M c B).trace⁻¹
    have hx : 0 ≤ x := inv_nonneg.mpr (positive_reading M hc hc1 ha).trace_nonneg
    have hy : 0 ≤ y := inv_nonneg.mpr (positive_reading M hc hc1 hb).trace_nonneg
    have hxy : x • A = y • B := by
      apply h _ _ (ha.smul hx) (hb.smul hy) ((rank_scale _ A).trans hr) ((rank_scale _ B).trans hk)
      · simp
      · rw [view_scale,view_scale]
        exact he
    have e := congrArg Matrix.trace hxy
    rw [trace_smul,trace_smul,ta,tb,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at e
    rw [← e] at hxy
    exact smul_right_injective _ (inv_ne_zero (survives hm true ha ta hc hc1)) hxy
  · exact h _ _ ha hb hr hk (fun _ => ta.trans tb.symm) he

theorem states_iff (hm : Separates M) (hf : ProfileFrame M P w) (hc : 0 < c)
    (hc1 : c ≤ 1) (raw : Bool) : onStates M c r k raw ↔ screen M P w c r k raw :=
  Iff.trans ⟨states_to_cone hm hc hc1,from_cone hm hc hc1⟩ (screen_iff hm hf hc.ne' raw)

end AegisOmega.Transfer.RankScreen
