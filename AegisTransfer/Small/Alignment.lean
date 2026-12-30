/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Outlier

/-! Any two pivots see a common half. The half is determined by the erased sensors alone. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


theorem side_mutual {r t v u : H} (ht : t ≠ 0) (hu : u ≠ 0) (hne : t ≠ u) :
    (side r t ∩ side v u).card = 16 := by
  have eq : side r t ∩ side v u = univ.filter fun s =>
      wint s t = wint r t ∧ wint s u = wint v u := by ext;simp [mem_side]
  have h : 4 * ((side r t ∩ side v u).card:ℤ) = ((univ : Finset H).card:ℤ) +
      wint r t * score univ t + wint v u * score univ u +
      wint r t * wint v u * score univ (mix t u) := by
    have one (S : Finset H) : (S.card : ℤ) = ∑ _ ∈ S, (1:ℤ) := by simp
    rw [eq,one,one univ,sum_filter]
    simp only [score,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [wint_right]
    rcases wint_cases r t with a|a <;> rcases wint_cases v u with b|b <;>
      rcases wint_cases s t with e|e <;> rcases wint_cases s u with d|d <;>
      simp [a,b,e,d]
  simp only [score_all,ht,hu,mix_eq_zero,hne,↓reduceIte,mul_zero,add_zero,
    show (univ : Finset H).card = 64 by decide] at h
  omega

theorem same_side {M : Finset H} (hc : M.card ≤ 25) {r t v u : H}
    (ht : t ≠ 0) (hu : u ≠ 0) (h1 : (M \ side r t).card + 22 ≤ M.card)
    (h2 : (M \ side v u).card + 22 ≤ M.card) : side r t = side v u := by
  have ho : 16 < (side r t ∩ side v u).card := by
    have sub : M ⊆ (side r t ∩ side v u) ∪ (M \ side r t ∪ M \ side v u) := by
      intro s hs
      by_cases h : s ∈ side r t
      · by_cases he : s ∈ side v u
        · exact mem_union_left _ (mem_inter.mpr ⟨h,he⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hs,he⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hs,h⟩))
    have h := (card_le_card sub).trans (card_union_le _ _)
    have k := card_union_le (M \ side r t) (M \ side v u)
    omega
  have he : t = u := Classical.byContradiction fun h => (ne_of_gt ho) (side_mutual ht hu h)
  subst u
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (side r t ∩ side v t).card by omega)
  have hx := (mem_side.mp (mem_inter.mp hs).1).symm.trans (mem_side.mp (mem_inter.mp hs).2)
  ext; simp only [mem_side,hx]

theorem two_lone {M : Finset H} (hc : M.card ≤ 25) {p q : H} {f g : H → ℂ}
    (hp : lone M p f) (hq : lone M q g) (hne : p ≠ q) :
    ∃ t r : H, t ≠ 0 ∧ (M \ side r t).card + 22 ≤ M.card ∧
      confined f r t ∧ confined g r t := by
  let S := insert p (insert q M)
  have sc : S.card ≤ M.card + 2 := (card_insert_le _ _).trans
    (Nat.succ_le_succ (card_insert_le _ _))
  have sub : M ⊆ S := (subset_insert _ _).trans (subset_insert _ _)
  obtain ⟨t,r,ht,h,hfg⟩ := shared_side (S:=S) (by omega) hp.2.2.1 hq.2.2.1
    (fun s hs => by simp only [S,mem_insert,not_or] at hs;exact hp.2.2.2 s hs.2.2 hs.1)
    (fun s hs => by simp only [S,mem_insert,not_or] at hs;exact hq.2.2.2 s hs.2.2 hs.2.1)
    hp.2.1 hq.2.1 (hp.2.2.2 q hq.1 hne.symm)
  refine ⟨t,r,ht,?_,fun s hs => (hfg s hs).1,fun s hs => (hfg s hs).2⟩
  have := card_le_card (sdiff_subset_sdiff sub (Subset.rfl : side r t ⊆ side r t))
  omega

theorem aligned {M : Finset H} (hc : M.card ≤ 25) (h : ¬UniquePivot M) :
    ∃ t r : H, t ≠ 0 ∧ (M \ side r t).card ≤ 3 ∧
      ∀ p f, lone M p f → confined f r t := by
  unfold UniquePivot at h
  push Not at h
  obtain ⟨p,q,f,g,hp,hq,hne⟩ := h
  obtain ⟨t,r,ht,hm,_⟩ := two_lone hc hp hq hne
  refine ⟨t,r,ht,by omega,?_⟩
  intro i z hz s hs
  by_cases he : i = p
  · obtain ⟨u,v,hu,hv,hz',_⟩ := two_lone hc hz hq (by rwa [he])
    rw [same_side hc ht hu hm hv] at hs
    exact hz' s hs
  obtain ⟨u,v,hu,hv,hz',_⟩ := two_lone hc hz hp he
  rw [same_side hc ht hu hm hv] at hs
  exact hz' s hs

end AegisOmega.Transfer.Small
