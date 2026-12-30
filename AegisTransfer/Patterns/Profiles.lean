/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Patterns.Return

/-! All visible pivots at once. The coefficients below may be complex
and the input block need not be positive or Hermitian. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
set_option maxHeartbeats 750000
set_option maxRecDepth 12000

def ProfileFrame (M P : Finset H) (w : H → H → ℂ) :=
  (∀ i, i ∈ P ↔ ∃ z, lone M i z) ∧
  (∀ i ∈ P, lone M i (w i) ∧ w i i = 1)

def Resolves (M P : Finset H) (w : H → H → ℂ) (T : Mixer) :=
  ∀ a : H → ℂ, (∀ u ∉ M, T (fun t => ∑ i ∈ P, a i * w i t * star (w i t)) u = 0) →
    ∀ i ∈ P, a i = 0

namespace Profiles
variable {M P : Finset H} {w : H → H → ℂ}

theorem choose_frame (M : Finset H) :
    ∃ (P : Finset H) (w : H → H → ℂ), ProfileFrame M P w := by
  classical
  let P := univ.filter fun i => ∃ z, lone M i z
  have mem (i : H) : i ∈ P ↔ ∃ z, lone M i z := by simp [P]
  have aux (i : H) : ∃ v, i ∈ P → lone M i v ∧ v i = 1 := by
    by_cases hi : i ∈ P
    · obtain ⟨z,hz⟩ := (mem i).mp hi
      refine ⟨fun t => (z i)⁻¹ * z t,fun _ =>
        ⟨⟨hz.1,?_,word_multiple hz.2.2.1 _,?_⟩,inv_mul_cancel₀ hz.2.1⟩⟩
      · exact mul_ne_zero (inv_ne_zero hz.2.1) hz.2.1
      · intro t ht hn
        simp [hz.2.2.2 t ht hn]
    · exact ⟨0,fun h => (hi h).elim⟩
  choose w hw using aux
  exact ⟨P,w,mem,hw⟩

/-- The evaluation matrix of the normalized profiles is an identity. -/
theorem count_pivots (h : ProfileFrame M P w) : P.card ≤ 19 := by
  classical
  have aux (i : P) : ∃ v, w i.val = wave v := (h.2 i.val i.property).1.2.2.1
  choose v hv using aux
  let A : Matrix P L ℂ := Matrix.of fun i x => (W i.val (thin x) : ℂ)
  let B : Matrix L P ℂ := Matrix.of fun x i => v i x
  have he : A * B = 1 := by
    ext i j : 1
    rw [Matrix.one_apply]
    change wave (v j) i.val = _
    rw [← hv j]
    split
    · subst j
      exact (h.2 i.val i.property).2
    · rename_i ne
      exact (h.2 j.val j.property).1.2.2.2 _ (h.2 i.val i.property).1.1
        (fun e => ne (Subtype.ext e))
  have hle := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [he,Matrix.rank_one,Fintype.card_coe] at hle
  exact hle.trans (le_of_eq (by decide : Fintype.card L = 19))

def assemble (P : Finset H) (w : H → H → ℂ) (a : H → ℂ) (s t : H) :=
  ∑ i ∈ P, a i * w i s * star (w i t)

theorem word_sum {f : H → H → ℂ} (hf : ∀ i ∈ P, Word (f i)) :
    Word (fun t => ∑ i ∈ P, f i t) := by
  classical
  induction P using Finset.induction with
  | empty =>
    refine ⟨0,?_⟩
    funext s
    simp [wave]
  | @insert i Q hi ih =>
    have hu := hf i (mem_insert_self _ _)
    have hv := ih (fun j hj => hf j (mem_insert_of_mem hj))
    have hw := word_mul_sub hu hv 1 (-1)
    simpa only [sum_insert hi,one_mul,neg_mul,sub_neg_eq_add] using hw

theorem is_block (h : ProfileFrame M P w) (a : H → ℂ) :
    Block (assemble P w a) := by
  constructor
  · intro t
    apply word_sum (P:=P) (f:=fun i s => a i * w i s * star (w i t))
    intro i hi
    have hw := word_multiple (h.2 i hi).1.2.2.1 (a i * star (w i t))
    convert hw using 1
    funext s
    ring
  · intro s
    apply word_sum (P:=P) (f:=fun i t => a i * w i s * star (w i t))
    exact fun i hi => word_multiple (word_star (h.2 i hi).1.2.2.1) _

theorem on_rectangle (h : ProfileFrame M P w) (a : H → ℂ)
    {s t : H} (hs : s ∉ M) (ht : t ∉ M) :
    assemble P w a s t = if s = t ∧ s ∈ P then a s else 0 := by
  unfold assemble
  by_cases hh : s = t ∧ s ∈ P
  · obtain ⟨rfl,hi⟩ := hh
    rw [ite_eq_left ⟨rfl,hi⟩,sum_eq_single_of_mem s hi]
    · simp [(h.2 s hi).2]
    · intro i hip hn
      simp [(h.2 i hip).1.2.2.2 s hs (Ne.symm hn)]
  · rw [ite_eq_right hh]
    apply sum_eq_zero
    intro i hi
    by_cases eq : s = i
    · subst i
      have ne : t ≠ s := fun e => hh ⟨e.symm,hi⟩
      simp [(h.2 s hi).1.2.2.2 t ht ne]
    · simp [(h.2 i hi).1.2.2.2 s hs eq]

theorem difference_block {Y Z : H → H → ℂ} (hY : Block Y) (hZ : Block Z) :
    Block (fun s t => Y s t - Z s t) := by
  constructor
  · intro t
    simpa only [one_mul] using word_mul_sub (hY.1 t) (hZ.1 t) 1 1
  · intro s
    simpa only [one_mul] using word_mul_sub (hY.2 s) (hZ.2 s) 1 1


/-- All quiet blocks, including their unobserved entries, are synthesized
from the visible diagonal coordinates on the pivots. -/
theorem decomposition (hm : Separates M) (h : ProfileFrame M P w)
    {Z : H → H → ℂ} (hb : Block Z) (hq : Quiet M Z) :
    Z = assemble P w (fun i => Z i i) := by
  let a : H → ℂ := fun i => Z i i
  have he : ∀ s ∉ M, ∀ t ∉ M, Z s t - assemble P w a s t = 0 := by
    intro s hs t ht
    rw [sub_eq_zero,on_rectangle h a hs ht]
    by_cases eq : s = t
    · subst t
      by_cases hi : s ∈ P
      · exact (ite_eq_left (And.intro rfl hi)).symm
      rw [ite_eq_right (fun v => hi v.2)]
      by_contra hn
      exact hi ((h.1 s).mpr ⟨Z s,hs,hn,hb.2 s,fun u hu e => hq s hs u hu e.symm⟩)
    · rw [ite_eq_right (fun v => eq v.1),hq s hs t ht eq]
  funext s t
  exact sub_eq_zero.mp (rectangle_zero hm (difference_block hb (is_block h a)) he s t)

/-- No continuity, linearity, or homogeneity of the mixer is required. -/
theorem all_profiles (hm : Separates M) (h : ProfileFrame M P w) (T : Mixer) :
    Detects M T ↔ Resolves M P w T := by
  constructor
  · intro hd a ha i hi
    have hq : Quiet M (assemble P w a) := by
      intro s hs t ht hn
      rw [on_rectangle h a hs ht,ite_eq_right (fun e => hn e.1)]
    have hz := hd _ (is_block h a) hq ha i i
    have hs := (h.2 i hi).1.1
    rwa [on_rectangle h a hs hs,ite_eq_left ⟨rfl,hi⟩] at hz
  · intro hr Z hb hq hT
    let a : H → ℂ := fun i => Z i i
    have e : Z = assemble P w a := decomposition hm h hb hq
    have hd : ∀ u ∉ M, T (fun t => assemble P w a t t) u = 0 := by
      rw [← e]
      exact hT
    have ha := hr a hd
    intro s t
    rw [e]
    exact sum_eq_zero fun i hi => by rw [ha i hi,zero_mul,zero_mul]

end Profiles
end AegisOmega.Transfer
