/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.TraceRow
public import AegisTransfer.Rank.Reference

/-! The signs of a single real dependence bound the two ranks separately. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.RankScreen
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open PhysicalCriterion Profiles Resonance.RankFive

variable {M P : Finset H} {w : H → H → ℂ} {c : ℝ} {r k : ℕ}

/-- Only a positive cone of a signed coefficient vector is counted. -/
def pos (P : Finset H) (a : H → ℝ) := P.filter fun i => 0 < a i

def expand (P : Finset H) (w : H → H → ℂ) (a : H → ℝ) :=
  Profiles.assemble P w (fun i => (a i:ℂ))

/-- The last row is included precisely for raw scalar data of states of equal trace. -/
def screen (M P : Finset H) (w : H → H → ℂ) (c : ℝ) (r k : ℕ) (raw : Bool) :=
  ∀ a : H → ℝ,
    (∀ u ∉ M, walk c 6 (fun t => expand P w a t t) u = 0) →
    (raw = true → (∑ t, expand P w a t t) = 0) →
    (pos P a).card ≤ r → (pos P (-a)).card ≤ k → ∀ i ∈ P, a i = 0

def unscaled (M : Finset H) (c : ℝ) (r k : ℕ) (raw : Bool) :=
  ∀ A B : Single, A.PosSemidef → B.PosSemidef → A.rank ≤ r → B.rank ≤ k →
    (raw = true → A.trace = B.trace) → viewAt M c A = viewAt M c B → A = B

def tall := extendBy (frame thin ∅) Unit

theorem tall_iso : tallᴴ * tall = 1 := extend_iso _ (frame_iso thin_injective) _

theorem expand_neg (P : Finset H) (w : H → H → ℂ) (a : H → ℝ) (s t : H) :
    expand P w (-a) s t = - expand P w a s t := by
  simp [expand,Profiles.assemble]

theorem first_count (hf : ProfileFrame M P w) {A B : Single}
    (hb : B.PosSemidef) {a : H → ℝ}
    (he : snapshot (A-B) = expand P w a) : (pos P a).card ≤ A.rank := by
  let pick : (pos P a) → H × Unit := fun i => (i.val,())
  let onP (i : pos P a) := (a i.val : ℂ)
  have mem (i : pos P a) : i.val ∈ P := (mem_filter.mp i.property).1
  have live (i : pos P a) : i.val ∉ M := (hf.2 _ (mem i)).1.1
  have he' : (encodeJoint thin ∅ A).submatrix pick pick =
      diagonal onP + (encodeJoint thin ∅ B).submatrix pick pick := by
    apply sub_eq_iff_eq_add.mp
    change (encodeJoint thin ∅ A - encodeJoint thin ∅ B).submatrix pick pick = _
    rw [← encoded_sub]
    ext i j : 1
    change snapshot (A-B) i.val j.val = _
    rw [he,expand,on_rectangle hf _ (live i) (live j),Matrix.diagonal_apply]
    simp only [mem, and_true, Subtype.val_inj, onP]
  have hp : (diagonal onP).PosDef := by
    apply Matrix.PosDef.diagonal
    exact fun i => Complex.pos_iff.mpr ⟨(mem_filter.mp i.property).2,rfl⟩
  have hd : ((encodeJoint thin ∅ A).submatrix pick pick).PosDef := by
    rw [he']
    exact hp.add_posSemidef ((hb.mul_mul_conjTranspose_same tall).submatrix pick)
  have h := Matrix.rank_of_isUnit _ hd.isUnit
  rw [Fintype.card_coe] at h
  exact h.ge.trans ((rank_submatrix_le _ _ _).trans (rank_compression tall A))

theorem negative_count (hf : ProfileFrame M P w) {A B : Single}
    (ha : A.PosSemidef) {a : H → ℝ}
    (he : snapshot (A-B) = expand P w a) : (pos P (-a)).card ≤ B.rank := by
  refine first_count hf ha ?_
  funext i j
  rw [expand_neg,← he]
  simp only [snapshot,encoded_sub,Matrix.sub_apply,neg_sub]

theorem coordinates (hm : Separates M) (hf : ProfileFrame M P w) {A B : Single}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hq : Quiet M (snapshot (A-B))) :
    ∃ a : H → ℝ, snapshot (A-B) = expand P w a := by
  let Z := snapshot (A-B)
  refine ⟨fun i => (Z i i).re,?_⟩
  have hr (X : Single) (hX : X.PosSemidef) (i : H) : (snapshot X i i).im = 0 :=
    (Complex.nonneg_iff.mp (show 0 ≤ snapshot X i i from (hX.mul_mul_conjTranspose_same tall).diag_nonneg)).2.symm
  have hi (i : H) : (Z i i).im = 0 := by
    change (encodeJoint thin ∅ (A-B) (i,()) (i,())).im = 0
    rw [encoded_sub,Matrix.sub_apply,Complex.sub_im]
    exact sub_eq_zero.mpr ((hr A ha i).trans (hr B hb i).symm)
  have eq : (fun i => ((Z i i).re:ℂ)) = fun i => Z i i := by
    funext i
    exact Complex.ext rfl (hi i).symm
  rw [expand,eq]
  exact decomposition hm hf (source_block (A-B) () ()) hq

theorem of_screen (hm : Separates M) (hf : ProfileFrame M P w)
    (hc : c ≠ 0) {raw : Bool} (h : screen M P w c r k raw) :
    unscaled M c r k raw := by
  intro A B ha hb hA hB ht he
  have hz : viewAt M c (A-B) = 0 := (view_sub _ _ _ _).trans (sub_eq_zero.mpr he)
  obtain ⟨hq,hdiag⟩ := (visible_zero M hc _).mp hz
  obtain ⟨a,heq⟩ := coordinates hm hf ha hb hq
  have ht' (h₁ : raw = true) : ∑ t, expand P w a t t = 0 := by
    rw [← heq,mass_snapshot,trace_sub,ht h₁,sub_self]
  rw [heq] at hdiag
  have h0 := h a hdiag ht' ((first_count hf hb heq).trans hA)
    ((negative_count hf ha heq).trans hB)
  apply sub_eq_zero.mp
  apply snapshot_zero
  rw [heq]
  funext s t
  exact sum_eq_zero fun i hi => by simp [h0 i hi]

end AegisOmega.Transfer.RankScreen
