/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Width

/-! A pair on at most 27 sites lies entirely on one sign half. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


theorem tile_sum (p q : Key) :
    4 * ((tile p ∩ tile q).card : ℤ) = (tile q).card +
      tone p.2.1 * score (tile q) (axisA p.1) + tone p.2.2 * score (tile q) (axisB p.1) +
      tone p.2.1 * tone p.2.2 * score (tile q) (axisC p.1) := by
  have he : tile p ∩ tile q = (tile q).filter fun s =>
      wint s (axisA p.1) = tone p.2.1 ∧ wint s (axisB p.1) = tone p.2.2 := by
    ext;simp [tile,and_comm]
  have one (S : Finset H) : (S.card : ℤ) = ∑ _ ∈ S, (1:ℤ) := by simp
  rw [he, one,one (tile q),sum_filter]
  unfold score
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  obtain ⟨i,a,b⟩ := p
  simp only [axisC,wint_right]
  rcases wint_cases s (axisA i) with hx|hx <;> rcases wint_cases s (axisB i) with hy|hy <;>
    cases a <;> cases b <;> simp [hx,hy,tone]

theorem tile_uniform (p : Key) {t : H} (ht : bearing p.1 t) {r s : H}
    (hr : r ∈ tile p) (hs : s ∈ tile p) : wint r t = wint s t := by
  obtain ⟨ha,hb⟩ := (mem_filter.mp hr).2
  obtain ⟨hc,hd⟩ := (mem_filter.mp hs).2
  rcases ht with rfl|rfl|rfl
  · exact ha.trans hc.symm
  · exact hb.trans hd.symm
  · rw [axisC,wint_right,wint_right,ha,hb,hc,hd]

theorem common (p q : Key) (hc : (tile p ∪ tile q).card ≤ 27) :
    ∃ t r : H, t ≠ 0 ∧ ∀ s ∈ tile p ∪ tile q, wint s t = wint r t := by
  have h1 := card_union_add_card_inter (tile p) (tile q)
  rw [size_tile,size_tile] at h1
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (tile p ∩ tile q).card by omega)
  obtain ⟨ha,hb,hc',_⟩ := axes_data p.1
  have ex : ∃ t : H, t ≠ 0 ∧ bearing p.1 t ∧ bearing q.1 t := by
    by_contra! hn
    have h := tile_sum p q
    rw [score_vanish q ha (hn _ ha (.inl rfl)),score_vanish q hb (hn _ hb (.inr (.inl rfl))),
      score_vanish q hc' (hn _ hc' (.inr (.inr rfl))),size_tile] at h
    simp only [mul_zero,add_zero] at h
    omega
  obtain ⟨t,ht,hp,hq⟩ := ex
  refine ⟨t,r,ht,fun s hs => ?_⟩
  rcases mem_union.mp hs with e|e
  · exact tile_uniform p hp e (mem_inter.mp hr).1
  · exact tile_uniform q hq e (mem_inter.mp hr).2

def side (r t : H) := univ.filter fun s => wint s t = wint r t

theorem mem_side {r t s : H} : s ∈ side r t ↔ wint s t = wint r t := by simp [side]

theorem side_card (r : H) {t : H} (ht : t ≠ 0) : (side r t).card = 32 := by
  have e : 2 * ((side r t).card : ℤ) =
      ((univ : Finset H).card : ℤ) + wint r t * score univ t := by
    have one (S : Finset H) : (S.card : ℤ) = ∑ _ ∈ S, (1:ℤ) := by simp
    rw [one,one univ,side,sum_filter,score,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rcases wint_cases s t with h|h <;> rcases wint_cases r t with k|k <;> simp [h,k]
  rw [score_all,ite_eq_right ht,mul_zero,add_zero,show (univ : Finset H).card = 64 by decide] at e
  omega


theorem wide_side {A B : Finset H} (ha : Realized A) (hb : Realized B)
    (h20 : A.card = 20) (hB : B.card ≤ 22) (h : (A ∪ B).card ≤ 27) :
    ∃ t r : H, t ≠ 0 ∧ A ∪ B ⊆ side r t := by
  obtain ⟨n,hn,rfl⟩ := small_int (by omega) ha
  obtain ⟨m,_,rfl⟩ := small_int (by omega) hb
  obtain ⟨p,e,he,hp⟩ := folded (n:=n) (by rw [count_support];exact h20.le.trans (by decide)) hn
  obtain ⟨r,hr⟩ := hn
  have hr' : wint r (axis p) = e := Classical.byContradiction fun h0 => hr (hp r h0)
  have hi : marked (zband n) ⊆ side r (axis p) := by
    intro s hs
    rw [mem_side,hr']
    exact Classical.byContradiction fun hn => mem_marked.mp hs (hp s hn)
  refine ⟨axis p,r,axis_facts.2 p,union_subset hi ?_⟩
  have hb' : -e = 1 ∨ -e = -1 := by omega
  have small : count (gateHalf p (-e) (zband m)) ≤ 7 := by
    rw [count_support]
    have hm : marked (gateHalf p (-e) (zband m)) ⊆
        (marked (zband n) ∪ marked (zband m)) \ marked (zband n) := by
      intro s hs
      have hy := mem_marked.mp hs
      simp only [gateHalf,ne_eq,ite_eq_right_iff,not_imp] at hy
      refine mem_sdiff.mpr ⟨mem_union_right _ (mem_marked.mpr hy.2),fun h0 => ?_⟩
      have he' := (mem_side.mp (hi h0)).trans hr'
      omega
    refine (card_le_card hm).trans ?_
    rw [card_sdiff_of_subset subset_union_left]
    omega
  intro s hs
  rw [mem_side,hr']
  by_contra hn
  have hneg : wint s (axis p) = -e := by have := wint_cases s (axis p);omega
  exact mem_marked.mp hs (by simpa [gateHalf,hneg] using vanish hb' small s)

theorem core_sides {A B : Finset H} (ha : Realized A) (hb : Realized B)
    (hA : A.card ≤ 22) (hB : B.card ≤ 22) (h : (A ∪ B).card ≤ 27) :
    ∃ t r : H, t ≠ 0 ∧ A ∪ B ⊆ side r t := by
  by_cases h0 : A.card = 20
  · exact wide_side ha hb h0 hB h
  by_cases h1 : B.card = 20
  · rw [union_comm] at h ⊢
    exact wide_side hb ha h1 hA h
  have tile16 (S : Finset H) (hs : Realized S) (hc : S.card ≤ 22) (hn : S.card ≠ 20) :
      ∃ p, S = tile p := by
    obtain ⟨z,hz,hne,rfl⟩ := hs
    have he := (either_size hz hne (by omega)).resolve_right hn
    obtain ⟨p,hp⟩ := (hidden_tile (by omega : (loc z).card ≤ 19)).mp
      (collisions ⟨z,hz,hne,rfl⟩)
    exact ⟨p,(eq_of_subset_of_card_le hp (by rw [size_tile,he])).symm⟩
  obtain ⟨p,rfl⟩ := tile16 A ha hA h0
  obtain ⟨q,rfl⟩ := tile16 B hb hB h1
  obtain ⟨t,r,ht,hu⟩ := common p q h
  exact ⟨t,r,ht,fun s hs => mem_side.mpr (hu s hs)⟩

theorem shared_side {S : Finset H} {f g : H → ℂ} {p q : H} (hc : S.card ≤ 27)
    (hf : Word f) (hg : Word g) (h1 : ∀ s ∉ S, f s = 0) (h2 : ∀ s ∉ S, g s = 0)
    (hp : f p ≠ 0) (hq : g q ≠ 0) (hq' : f q = 0) :
    ∃ t r : H, t ≠ 0 ∧ (S \ side r t).card + 24 ≤ S.card ∧
    ∀ s ∉ side r t, f s = 0 ∧ g s = 0 := by
  obtain ⟨A,B,ha,hb,hA,hB,hi,hl,hfg⟩ := small_basis hc hf hg h1 h2 hp hq hq'
  obtain ⟨t,r,ht,h⟩ := core_sides ha hb hA hB ((card_le_card hi).trans hc)
  refine ⟨t,r,ht,?_,fun s hs => hfg s (fun he => hs (h he))⟩
  have he := card_le_card (sdiff_subset_sdiff (Subset.rfl : S ⊆ S) h)
  have hle := card_le_card hi
  rw [card_sdiff_of_subset hi] at he
  omega

end AegisOmega.Transfer.Small
