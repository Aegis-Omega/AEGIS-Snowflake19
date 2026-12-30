/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Pairs

/-! Every nonzero value of a word on at most nineteen rows is adjacent to a zero.
The exceptional positions on the zero side of a derivative would occur in pairs. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 245000
set_option maxRecDepth 22000

namespace Stars

def quiet (n : L → ℤ) (i : V) := univ.filter fun s => zband n s ≠ 0 ∧ diff n i s = 0

theorem mem_quiet {n : L → ℤ} {i : V} {s : H} :
    s ∈ quiet n i ↔ zband n s ≠ 0 ∧ diff n i s = 0 := by simp [quiet]

theorem quiet_flip {n : L → ℤ} {i : V} {s : H} (hs : s ∈ quiet n i) :
    flip i s ∈ quiet n i := by
  obtain ⟨h,h'⟩ := mem_quiet.mp hs
  have e := sub_eq_zero.mp h'
  exact mem_quiet.mpr ⟨e ▸ h,by rw [diff,twice,← e,sub_self]⟩

theorem few_quiet {n : L → ℤ} (h : count (zband n) ≤ 19) {i : V}
    (ha : (active n i).Nonempty) : (quiet n i).card ≤ 3 := by
  let F := zband n
  have he (s : H) :
      live (diff n i s) + (if s ∈ quiet n i then 2 else 0) ≤
        live (F s) + live (F (flip i s)) := by
    by_cases hs : s ∈ quiet n i
    · obtain ⟨h1,h2⟩ := mem_quiet.mp hs
      rw [ite_eq_left hs,h2]
      have hh : F s = F (flip i s) := sub_eq_zero.mp h2
      change F s ≠ 0 at h1
      rw [← hh]
      simp [live,h1]
    · rw [ite_eq_right hs,add_zero]
      exact live_diff _ _
  have ht := sum_le_sum (s:=univ) fun s _ => he s
  rw [sum_add_distrib,sum_add_distrib,sum_flip i (fun t => live (F t))] at ht
  have hh : (∑ s, if s ∈ quiet n i then 2 else 0 : ℕ) = (quiet n i).card * 2 := by
    rw [← sum_filter]
    simp
  rw [hh] at ht
  change count (diff n i) + _ ≤ count (zband n) + count (zband n) at ht
  rw [size32 h ha] at ht
  omega

theorem pair_collision {n : L → ℤ} {i : V} (h : (quiet n i).card ≤ 3)
    {s t : H} (hs : s ∈ quiet n i) (ht : t ∈ quiet n i)
    (hne : s ≠ t) (hn : s ≠ flip i t) : False := by
  have h4 : ({s, flip i s, t, flip i t} : Finset H).card = 4 := by
    refine card_eq_four.mpr ⟨s,flip i s,t,flip i t,(flip_ne i s).symm,hne,hn,?_,?_,(flip_ne i t).symm,rfl⟩
    · exact fun e => hn (by rw [← e,twice])
    · exact fun e => hne (by simpa using congrArg (flip i) e)
  have sub : ({s, flip i s, t, flip i t} : Finset H) ⊆ quiet n i := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hs,quiet_flip hs,ht,quiet_flip ht⟩
  have := card_le_card sub
  omega

theorem some_star {n : L → ℤ} (h : count (zband n) ≤ 19) {s : H} (hs : zband n s ≠ 0) :
    ∃ i : V, (active n i).Nonempty := by
  by_contra! h0
  have const (u : H) : zband n u = n 0 := by
    unfold zband
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · rw [show thin 0 = 0 by decide,wint_zero,one_mul]
    · intro x _ hx
      obtain ⟨i,hi⟩ := every_edge x hx
      have he : n x = 0 := by
        by_contra hn
        have hu : x ∈ active n i := mem_active.mpr ⟨hi,hn⟩
        simp [h0] at hu
      rw [he,mul_zero]
  rw [const s] at hs
  have hh : count (zband n) = 64 := by simp [count,const,live,hs,H]
  omega

theorem neighbour_zero {n : L → ℤ} (h : count (zband n) ≤ 19) {s : H} (hs : zband n s ≠ 0) :
    ∃ r, zband n (flip r s) = 0 := by
  by_contra! h0
  obtain ⟨i,ha⟩ := some_star h hs
  obtain ⟨x,y,hxy,he,_⟩ := two h ha
  have hx : x ∈ active n i := by simp [he]
  have hy : y ∈ active n i := by simp [he]
  obtain ⟨j,_,hj,ej⟩ := isolate hx
  obtain ⟨k,_,hk,ek⟩ := isolate hy
  have hjk : j ≠ k := fun e => hxy ((ej y hy).mp ((hk j).mpr (Or.inr e)))
  have fq := few_quiet h ha
  have hit (r t : V) (hrt : r ≠ t) (hr : diff n i (flip r s) = 0)
      (ht : diff n i (flip t s) = 0) : False :=
    pair_collision fq (mem_quiet.mpr ⟨h0 r,hr⟩) (mem_quiet.mpr ⟨h0 t,ht⟩)
      (disjoint i r t hrt s).1 (disjoint i r t hrt s).2
  by_cases hd : diff n i s = 0
  · obtain ⟨r,t,hr,hrj,hrk,ht,htj,htk,hrt⟩ := two_others i j k
    have off (u : V) (ui : u ≠ i) (uj : u ≠ j) (uk : u ≠ k) : diff n i (flip u s) = 0 := by
      have hn : ¬crosses u x := by rw [hj];simp [ui,uj]
      have hn' : ¬crosses u y := by rw [hk];simp [ui,uk]
      rw [← hd,diff_sum,diff_sum,he,sum_pair hxy,sum_pair hxy,term_flip,term_flip,
        ite_eq_right hn,ite_eq_right hn']
    exact hit r t hrt (off r hr hrj hrk) (off t ht htj htk)
  · have other (t : H) (hh : live (diff n i s) + live (diff n i t) = 1) :
        diff n i t = 0 := by
      by_contra hn
      simp [live,hd,hn] at hh
    exact hit j k hjk (other _ (flip_pair h hx ej s)) (other _ (flip_pair h hy ek s))

theorem all_steps {n : L → ℤ} (h : count (zband n) ≤ 19)
    {G : Finset H} (hg : 13 ≤ G.card) (hp : ∀ s ∈ G, zband n s = 4 ∨ zband n s = -4)
    (s : H) : zband n s = 0 ∨ zband n s = 4 ∨ zband n s = -4 := by
  by_cases hs : zband n s = 0
  · exact Or.inl hs
  obtain ⟨i,hi⟩ := neighbour_zero h hs
  have := step_values h hg hp i s
  rwa [diff,hi,sub_zero] at this

end Stars
end AegisOmega.Transfer
