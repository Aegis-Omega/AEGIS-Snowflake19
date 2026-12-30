/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Derivatives

/-! Two independent complex words need at least 24 coordinates in their joint support.
This second generalized weight controls the loss of diagonal data. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 350000
set_option maxRecDepth 22000

namespace Stars

theorem support16 {v : L → ℂ} (h : ∃ t, wave v t ≠ 0) : 16 ≤ (loc (wave v)).card := by
  by_contra! hn
  obtain ⟨t,ht⟩ := h
  exact ht (word_zero ⟨v,rfl⟩ (M:=loc (wave v)) (by omega)
    (fun i hi => Classical.byContradiction fun e => hi (mem_loc.mpr e)) t)

/-- A coefficient killed in the second word either leaves a constant fibre
or gives a second difference invariant under the matching flip. -/
theorem independent_edge {S : Finset H} {v w : L → ℂ}
    (hv : ∀ s ∉ S, wave v s = 0) (hw : ∀ s ∉ S, wave w s = 0)
    (hw' : ∃ t, wave w t ≠ 0) {x : L} {i : V} (hi : crosses i x)
    (hx : v x ≠ 0) (hx' : w x = 0) : 24 ≤ S.card := by
  have init := large_jump hi hx
  by_cases h : ∃ y, crosses i y ∧ w y ≠ 0
  · obtain ⟨y,hy,hy'⟩ := h
    obtain ⟨j,hj,hj'⟩ := dispersed hi hx
    let P := loc (jump v i) ∪ loc (jump w i)
    have ha := pairing j (S:=P) (A:=univ) (B:=loc (jump w i)) (fun s _ => by
      by_cases hs : jump v i s = 0
      · exact Or.inr (mem_union_left _ (mem_loc.mpr fun he => hj s (hs.trans he.symm)))
      · exact Or.inl (mem_union_left _ (mem_loc.mpr hs))) (fun s hs => by
        refine ⟨mem_union_right _ hs,mem_union_right _ (mem_loc.mpr ?_)⟩
        rw [← hj' w hx' s]
        exact mem_loc.mp hs)
    have hb := pairing i (S:=S) (A:=P) (B:=∅) (fun s hs => by
      rcases mem_union.mp hs with he|he
      · exact jump_pair hv i s he
      · exact jump_pair hw i s he) (by simp)
    have hl := large_jump hy hy'
    have h64 : (univ : Finset H).card = 64 := by simp [H]
    omega
  · have hz (s : H) : wave w s = wave w (flip i s) := by
      apply sub_eq_zero.mp
      change jump w i s = 0
      rw [jump_eq]
      refine sum_eq_zero fun y _ => ?_
      by_cases hiy : crosses i y
      · have hy : w y = 0 := Classical.byContradiction fun he => h ⟨y,hiy,he⟩
        simp [hy]
      · simp [hiy]
    have hl := support16 hw'
    have hh := pairing i (S:=S) (A:=loc (jump v i)) (B:=loc (wave w)) (jump_pair hv i)
      (fun s hs => ⟨Classical.byContradiction fun he => mem_loc.mp hs (hw _ he),
        Classical.byContradiction fun he => mem_loc.mp hs ((hz s).trans (hw _ he))⟩)
    omega

theorem edge_present {S : Finset H} {v : L → ℂ} (hc : S.card ≤ 23)
    (hv : ∀ s ∉ S, wave v s = 0) {s : H} (hs : wave v s ≠ 0) :
    ∃ x, x ≠ 0 ∧ v x ≠ 0 := by
  by_contra! hn
  have he (r : H) : wave v r = v 0 := by
    rw [wave,sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [show thin 0 = 0 by decide]
    · intro x _ hx
      rw [hn x hx,mul_zero]
  have lt : S.card < (univ : Finset H).card := by simpa [H] using (show S.card < 64 by omega)
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card lt
  exact hs ((he s).trans ((he r).symm.trans (hv _ hr)))

theorem combine (v w : L → ℂ) (a b : ℂ) (s : H) :
    wave (fun x => a * v x - b * w x) s = a * wave v s - b * wave w s := by
  simp only [wave,Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

end Stars
open Stars

/-- Even without an injectivity hypothesis the common kernel on 23 sites
has dimension at most one. The pointwise identity is the vanishing of every
two by two minor of the two sampled words. -/
theorem proportional23 {S : Finset H} (h : S.card ≤ 23)
    {f g : H → ℂ} (hf : Word f) (hg : Word g)
    (hz : ∀ s ∉ S, f s = 0) (hk : ∀ s ∉ S, g s = 0)
    (s t : H) : f s * g t = f t * g s := by
  obtain ⟨v,rfl⟩ := hf
  obtain ⟨w,rfl⟩ := hg
  by_cases h0 : ∃ u, wave v u ≠ 0
  · obtain ⟨u,hu⟩ := h0
    obtain ⟨x,hx,hx'⟩ := edge_present h hz hu
    obtain ⟨i,hi⟩ := every_edge x hx
    let a := fun y => v x * w y - w x * v y
    have ha (r : H) : v x * wave w r = w x * wave v r := by
      apply sub_eq_zero.mp
      rw [← combine]
      by_contra hn
      have hh := independent_edge (w:=a) hz (fun p hp => by
        dsimp only [a]
        rw [combine,hk p hp,hz p hp,mul_zero,mul_zero,sub_zero]) ⟨r,hn⟩ hi hx' (by dsimp [a]; ring)
      omega
    apply mul_left_cancel₀ hx'
    rw [mul_left_comm,ha t,mul_left_comm (v x),ha s]
    ring
  · push Not at h0
    simp only [h0,zero_mul]

def UniquePivot (M : Finset H) :=
  ∀ ⦃s t : H⦄ ⦃z w : H → ℂ⦄, lone M s z → lone M t w → s = t

theorem one_pivot21 {M : Finset H} (hc : M.card ≤ 21) : UniquePivot M := by
  intro s t z w hz hw
  by_contra h
  let S := insert s (insert t M)
  have hs : S.card ≤ 23 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ hc)))
  have e := proportional23 hs hz.2.2.1 hw.2.2.1
    (fun r hr => by simp only [S,mem_insert,not_or] at hr; exact hz.2.2.2 r hr.2.2 hr.1)
    (fun r hr => by simp only [S,mem_insert,not_or] at hr; exact hw.2.2.2 r hr.2.2 hr.2.1) s t
  rw [hw.2.2.2 s hz.1 h,mul_zero] at e
  exact mul_ne_zero hz.2.1 hw.2.1 e

end AegisOmega.Transfer
