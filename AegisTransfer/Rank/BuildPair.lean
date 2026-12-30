/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.Signed

/-! Build the two positive matrices directly from any signed dependence. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.RankScreen
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open PhysicalCriterion Profiles Resonance.RankFive

variable {M P : Finset H} {w : H → H → ℂ} {c : ℝ} {r k : ℕ}

def positivePart (a : H → ℝ) (i : H) := if 0 < a i then a i else 0

theorem split (P : Finset H) (w : H → H → ℂ) (a : H → ℝ) :
    expand P w (positivePart a) - expand P w (positivePart (-a)) = expand P w a := by
  funext s t
  have h (i : H) : positivePart a i - positivePart (-a) i = a i := by
    unfold positivePart
    simp only [Pi.neg_apply]
    split_ifs <;> linarith
  simp only [expand,Profiles.assemble,Pi.sub_apply,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul,← sub_mul,← Complex.ofReal_sub,h]

def profiles (P : Finset H) (w : H → H → ℂ) (a : H → ℝ) :
    Matrix (H × Unit) (pos P a) ℂ := Matrix.of fun s i => w i.val s.1

def gram (P : Finset H) (w : H → H → ℂ) (a : H → ℝ) :=
  profiles P w a * diagonal (fun i : pos P a => (a i.val:ℂ)) * (profiles P w a)ᴴ

theorem gram_entry (P : Finset H) (w : H → H → ℂ) (a : H → ℝ) (s t : H) :
    gram P w a (s,()) (t,()) = expand P w (positivePart a) s t := by
  unfold gram
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,profiles,conjTranspose_apply,of_apply]
  have h := (Finset.sum_attach (pos P a)
    (fun i => w i s * (a i:ℂ) * star (w i t)))
  rw [show (univ : Finset ↥(pos P a)) = (pos P a).attach by rfl,h]
  unfold pos
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 < a i <;> simp [positivePart,h,mul_comm]

theorem gram_pos (P : Finset H) (w : H → H → ℂ) (a : H → ℝ) :
    (gram P w a).PosSemidef := by
  have hh : (diagonal (fun i : pos P a => (a i.val:ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.nonneg_iff.mpr ⟨(mem_filter.mp i.property).2.le,rfl⟩
  exact hh.mul_mul_conjTranspose_same _

theorem gram_rank (P : Finset H) (w : H → H → ℂ) (a : H → ℝ) :
    (gram P w a).rank ≤ (pos P a).card := by
  unfold gram
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans ?_)
  simpa only [Fintype.card_coe] using rank_le_card_width (profiles P w a)

theorem produces (hf : ProfileFrame M P w) (a : H → ℝ) :
    ∃ A : Single, A.PosSemidef ∧ A.rank ≤ (pos P a).card ∧
      snapshot A = expand P w (positivePart a) := by
  obtain ⟨A,hA⟩ := Profiles.realizes
    (Profiles.is_block hf (fun i => (positivePart a i:ℂ)))
  have he : encodeJoint thin ∅ A = gram P w a := by
    ext ⟨s,⟨⟩⟩ ⟨t,⟨⟩⟩ : 1
    rw [gram_entry]
    exact hA s t
  have er : A = tallᴴ * gram P w a * (tallᴴ)ᴴ := by
    rw [← he,conjTranspose_conjTranspose]
    exact (lift_pull tall tall_iso A).symm
  refine ⟨A,?_,?_,funext fun s => funext (hA s)⟩
  · rw [er]
    exact (gram_pos P w a).mul_mul_conjTranspose_same _
  · rw [er]
    exact (rank_compression _ _).trans (gram_rank _ _ _)

theorem to_screen (hf : ProfileFrame M P w) (hc : c ≠ 0) {raw : Bool}
    (h : unscaled M c r k raw) : screen M P w c r k raw := by
  intro a hdiag ht hr hk
  obtain ⟨A,ha,hA,eA⟩ := produces hf a
  obtain ⟨B,hb,hB,eB⟩ := produces hf (-a)
  have he : snapshot (A-B) = expand P w a := by
    rw [← RankScreen.split,← eA,← eB]
    funext s t
    simp only [snapshot,encoded_sub,Matrix.sub_apply,Pi.sub_apply]
  have hq : Quiet M (snapshot (A-B)) := by
    rw [he]
    intro s hs t hv hn
    rw [expand,on_rectangle hf _ hs hv, ite_eq_right (fun e => hn e.1)]
  have htrace (hrw : raw = true) : A.trace = B.trace := by
    rw [← sub_eq_zero,← trace_sub,← mass_snapshot,he,ht hrw]
  have hread : viewAt M c A = viewAt M c B := by
    rw [← sub_eq_zero,← view_sub]
    exact (visible_zero M hc _).mpr ⟨hq,by rw [he];exact hdiag⟩
  have eq := h A B ha hb (hA.trans hr) (hB.trans hk) htrace hread
  intro i hi
  have hv := (hf.2 i hi).1.1
  have hd := congrFun (congrFun he i) i
  rw [expand,on_rectangle hf _ hv hv,ite_eq_left ⟨rfl,hi⟩,eq,sub_self] at hd
  simpa [snapshot,encodeJoint,liftOp] using hd.symm

theorem screen_iff (hm : Separates M) (hf : ProfileFrame M P w) (hc : c ≠ 0) (raw : Bool) :
    unscaled M c r k raw ↔ screen M P w c r k raw :=
  ⟨to_screen hf hc, of_screen hm hf hc⟩

end AegisOmega.Transfer.RankScreen
