/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Corner

/-! Every nonzero word on fewer than 24 sites has a vertex with exactly two active edges. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

theorem eq_zero_at {n : L → ℤ} (h : count (zband n) ≤ 23) (i : V) :
    ∃ s, diff n i s = 0 := by
  by_contra! hn
  have hm : count (diff n i) = 64 := by simp [count,live,hn,H]
  have := diff_size n i
  omega

theorem active_some {n : L → ℤ} (h : count (zband n) ≤ 23)
    (hne : ∃ s, zband n s ≠ 0) : ∃ i : V, (Stars.active n i).Nonempty := by
  by_contra! hn
  have he (x : L) (hx : x ≠ 0) : n x = 0 := by
    by_contra ha
    obtain ⟨i,hi⟩ := every_edge x hx
    exact (show (Stars.active n i).Nonempty from ⟨x,Stars.mem_active.mpr ⟨hi,ha⟩⟩).ne_empty (hn i)
  have hz (s : H) : zband n s = n 0 := by
    rw [zband,sum_eq_single 0]
    · rw [show thin 0 = 0 by decide,wint_zero,one_mul]
    · intro x _ hx
      rw [he x hx,mul_zero]
    · simp
  obtain ⟨s,hs⟩ := hne
  rw [hz] at hs
  simp [count,hz,live,hs,H] at h

theorem triple_excluded {n : L → ℤ} (h : count (zband n) ≤ 23) (i : V) :
    (Stars.active n i).card ≠ 3 := by
  intro hn
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp (show 2 < (Stars.active n i).card by omega)
  have he : Stars.active n i = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hx,hy,hz]
    · simp [hn,hxy,hxz,hyz]
  obtain ⟨j,_,_,hj⟩ := isolate hx
  obtain ⟨k,_,_,hk⟩ := isolate hy
  obtain ⟨l,_,_,hl⟩ := isolate hz
  let F := fun s => live (diff n i s)
  have lower (s : H) : 3 ≤ F s + F (Stars.flip j s) + F (Stars.flip k s) + F (Stars.flip l s) := by
    dsimp only [F]
    rw [single_flip hx hj,single_flip hy hk,single_flip hz hl]
    have h1 := term_nonzero hx s
    have h2 := term_nonzero hy s
    have h3 := term_nonzero hz s
    rw [diff_sum,he,sum_insert (by simp [hxy,hxz]),sum_pair hyz]
    unfold live
    split_ifs <;> omega
  have ht := sum_le_sum (s:=univ) fun s _ => lower s
  simp only [sum_add_distrib] at ht
  rw [sum_flip j F,sum_flip k F,sum_flip l F] at ht
  have hs : (∑ _ : H, 3 : ℕ) = 192 := by simp [H]
  rw [hs] at ht
  have hv : ∑ s, F s = count (diff n i) := rfl
  rw [hv] at ht
  have := diff_size n i
  omega

def shade (i : V) : Fin 4 :=
  ([0,1,2,0,1,2,3] : List (Fin 4)).getD i.val 0

theorem coloring : ∀ i j : V, i ≠ j → shade i = shade j →
    ∀ x : L, crosses i x → ¬crosses j x := by decide

theorem small_star {n : L → ℤ} (h : count (zband n) ≤ 23)
    (hne : ∃ s, zband n s ≠ 0) :
    ∃ i, (Stars.active n i).card = 2 := by
  by_contra! h2
  let A := univ.filter fun i => (Stars.active n i).Nonempty
  have member (i : V) : i ∈ A ↔ (Stars.active n i).Nonempty := by simp [A]
  have heavy (i : V) (hi : i ∈ A) : 4 ≤ (Stars.active n i).card := by
    have hp := card_pos.mpr ((member _).mp hi)
    have h1 : (Stars.active n i).card ≠ 1 := by
      intro he
      obtain ⟨x,hx⟩ := card_eq_one.mp he
      obtain ⟨s,hs⟩ := eq_zero_at h i
      have hc := term_nonzero (show x ∈ Stars.active n i by simp [hx]) s
      rw [diff_sum,hx,sum_singleton] at hs
      exact hc (by omega)
    have h3 := triple_excluded h i
    have := h2 i
    omega
  obtain ⟨i,hi⟩ := active_some h hne
  have largeA : 4 < A.card := by
    have hs : Stars.active n i ⊆ (A.erase i).image (edge i) := by
      intro x hx
      obtain ⟨j,hij,hj,hc⟩ := star_data i x (Stars.mem_active.mp hx).1
      have ha : j ∈ A := (member j).mpr ⟨x,Stars.mem_active.mpr
        ⟨(hc j).mpr (Or.inr rfl),(Stars.mem_active.mp hx).2⟩⟩
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨hij.symm,ha⟩,hj⟩
    have him := (card_le_card hs).trans card_image_le
    rw [card_erase_of_mem ((member i).mpr hi)] at him
    have := heavy i ((member i).mpr hi)
    omega
  have hn : ¬Set.InjOn shade (↑A) := by
    intro he
    have hu : (A.image shade).card ≤ 4 := by
      simpa using (card_le_univ (A.image shade))
    rw [card_image_of_injOn he] at hu
    omega
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,he,hab⟩ := hn
  have hd : Disjoint (Stars.active n a) (Stars.active n b) := by
    exact disjoint_left.mpr fun x hx hy =>
      coloring _ _ hab he _ (Stars.mem_active.mp hx).1 (Stars.mem_active.mp hy).1
  have ha' := heavy a ha
  have hb' := heavy b hb
  obtain ⟨x,hx⟩ := (member a).mp ha
  obtain ⟨j,haj,hj,hc⟩ := isolate hx
  have hjb : j ≠ b := by
    rintro rfl
    exact disjoint_left.mp hd hx (Stars.mem_active.mpr
      ⟨(hj j).mpr (Or.inr rfl),(Stars.mem_active.mp hx).2⟩)
  have hjA : j ∈ A := (member j).mpr ⟨x,Stars.mem_active.mpr
    ⟨(hj j).mpr (Or.inr rfl),(Stars.mem_active.mp hx).2⟩⟩
  have sub : Stars.active n j ⊆ {edge j a, edge j b} := by
    intro y hy
    obtain ⟨k,_,hk,hk'⟩ := star_data j y (Stars.mem_active.mp hy).1
    rcases covered h (by omega) (by omega) hd (Stars.mem_active.mp hy).2 with h'|h'
    · have hka := ((hk' a).mp h').resolve_left haj
      rw [hka]
      simp [hk]
    · have hkb := ((hk' b).mp h').resolve_left hjb.symm
      rw [hkb]
      simp [hk]
  have hL := card_le_card sub
  have hU : ({edge j a,edge j b} : Finset L).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have := heavy j hjA
  omega

end AegisOmega.Transfer.Small
