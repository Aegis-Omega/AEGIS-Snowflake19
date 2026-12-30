/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Bands

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

theorem nearby_score {M : Finset H} (hm : M.card ≤ 23) {p : Key}
    (h : tile p ⊆ M) (t : H) : |score M t - score (tile p) t| ≤ 7 := by
  have h1 : (M \ tile p).card ≤ 7 := by rw [card_sdiff_of_subset h,size_tile];omega
  have h2 : score M t - score (tile p) t = score (M \ tile p) t := by
    unfold score
    exact sub_eq_iff_eq_add.mpr (sum_sdiff h).symm
  rw [h2,score]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ha (s : H) : |wint s t| = 1 := by
    rcases wint_cases s t with e|e <;> simp [e]
  simp only [ha,sum_const,nsmul_eq_mul,mul_one]
  omega

/-- No 23-element set can hide two distinct tiles. -/
theorem isolated_tile {M : Finset H} (hm : M.card ≤ 23) {p q : Key}
    (hp : tile p ⊆ M) (hq : tile q ⊆ M) : p = q := by
  have hd (t : H) : -14 ≤ score (tile p) t - score (tile q) t ∧
      score (tile p) t - score (tile q) t ≤ 14 := by
    have ha := abs_le.mp (nearby_score hm hp t)
    have hb := abs_le.mp (nearby_score hm hq t)
    omega
  have hh : p.1 = q.1 := by
    by_contra hn
    rcases distinguish _ _ hn with e|e
    · have h := hd (axisA p.1)
      rw [score_a,score_vanish q (axes_data p.1).1 e] at h
      unfold tone at h
      split at h <;> omega
    · have h := hd (axisB p.1)
      rw [score_b,score_vanish q (axes_data p.1).2.1 e] at h
      unfold tone at h
      split at h <;> omega
  have h1 := hd (axisA p.1)
  have h2 := hd (axisB p.1)
  rw [score_a,hh,score_a] at h1
  rw [score_b,hh,score_b] at h2
  have eq (a b : Bool) (h : -14 ≤ 16 * tone a - 16 * tone b ∧ 16 * tone a - 16 * tone b ≤ 14) :
      a = b := by cases a <;> cases b <;> norm_num [tone] at *
  exact Prod.ext hh (Prod.ext (eq _ _ h1) (eq _ _ h2))

def bad16 : Finset (Finset H) := univ.image tile
def extendTile (p : Key) := (univ \ tile p).image (fun x => insert x (tile p))
def bad17 : Finset (Finset H) := univ.biUnion extendTile

theorem exact16 (M : Finset H) : M ∈ bad16 ↔ M.card = 16 ∧ ∃ p : Key, tile p ⊆ M := by
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact ⟨size_tile p,p,Subset.rfl⟩
  · rintro ⟨hc,p,hp⟩
    exact mem_image.mpr ⟨p,mem_univ _,eq_of_subset_of_card_le hp (by rw [hc,size_tile])⟩

theorem extension_iff (M : Finset H) (p : Key) :
    M ∈ extendTile p ↔ M.card = 17 ∧ tile p ⊆ M := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,size_tile],subset_insert _ _⟩
  · rintro ⟨hc,hp⟩
    have he : (M \ tile p).card = 1 := by rw [card_sdiff_of_subset hp,hc,size_tile]
    obtain ⟨x,hx⟩ := card_eq_one.mp he
    have hi := mem_sdiff.mp (show x ∈ M \ tile p by simp [hx])
    refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,hi.2⟩,?_⟩
    exact eq_of_subset_of_card_le (insert_subset hi.1 hp)
      (by rw [hc,card_insert_of_notMem hi.2,size_tile])

theorem exact17 (M : Finset H) : M ∈ bad17 ↔ M.card = 17 ∧ ∃ p : Key, tile p ⊆ M := by
  simp only [bad17,mem_biUnion,mem_univ,true_and,extension_iff,exists_and_left]

theorem bad16_card : bad16.card = 284 := by
  have hin : Function.Injective tile := fun p q he =>
    isolated_tile (M:=tile p) (by rw [size_tile];decide) Subset.rfl he.ge
  rw [bad16,card_image_of_injective _ hin,card_univ]
  simp [Key,Index71]

theorem extend_card (p : Key) : (extendTile p).card = 48 := by
  have hin : Set.InjOn (fun x => insert x (tile p)) ↑(univ \ tile p : Finset H) := by
    intro x hx y _ he
    have hn := (mem_sdiff.mp hx).2
    change insert x (tile p) = insert y (tile p) at he
    have h : x ∈ insert y (tile p) := by rw [← he];exact mem_insert_self _ _
    exact (mem_insert.mp h).resolve_right hn
  rw [extendTile,card_image_of_injOn hin,card_sdiff_of_subset (subset_univ _),size_tile]
  simp [H]

theorem bad17_card : bad17.card = 13632 := by
  have hf : (↑(univ : Finset Key) : Set Key).PairwiseDisjoint extendTile := by
    intro p _ q _ hne
    refine disjoint_left.mpr fun M hp hq => ?_
    obtain ⟨he,hs⟩ := (extension_iff M p).mp hp
    exact hne (isolated_tile (by omega : M.card ≤ 23) hs ((extension_iff M q).mp hq).2)
  rw [bad17,card_biUnion hf]
  simp [extend_card,Key,Index71]

/-- The same catalogue applies to both lifts, independently of the nonzero
contrast. These are all failing patterns of size at most seventeen. -/
theorem full_catalogue {M : Finset H} (hM : M.card ≤ 17) (b : Bool)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Collision thin b M c ↔ M ∈ bad16 ∨ M ∈ bad17 := by
  rw [two_channels_four hM b hc hc1,four_iff_tile hM,exact16,exact17]
  constructor
  · rintro ⟨p,hp⟩
    have h := card_le_card hp
    rw [size_tile] at h
    rcases (show M.card = 16 ∨ M.card = 17 by omega) with he|he
    · exact Or.inl ⟨he,p,hp⟩
    · exact Or.inr ⟨he,p,hp⟩
  · rintro (h|h) <;> exact h.2

end AegisOmega.Transfer
