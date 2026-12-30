/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Gap

/-! Count actual rank failures. No literal table occurs in the definition being counted. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 300000
set_option maxRecDepth 22000

open scoped Classical in
def failures (k : ℕ) : Finset (Finset H) :=
  (powersetCard k univ).filter fun M => ¬Separates M

theorem mem_failures (k : ℕ) (M : Finset H) :
    M ∈ failures k ↔ M.card = k ∧ ¬Separates M := by
  simp only [failures,mem_filter,mem_powersetCard,subset_univ,true_and]

def supersets (p : Key) (k : ℕ) :=
  (powersetCard k (univ \ tile p)).image fun T => tile p ∪ T

theorem mem_supersets (M : Finset H) (p : Key) (k : ℕ) :
    M ∈ supersets p k ↔ M.card = 16 + k ∧ tile p ⊆ M := by
  constructor
  · intro h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    obtain ⟨ht,hk⟩ := mem_powersetCard.mp ht
    have hdis : Disjoint (tile p) T :=
      disjoint_left.mpr fun _ he he' => (mem_sdiff.mp (ht he')).2 he
    exact ⟨by rw [card_union_of_disjoint hdis,size_tile,hk],subset_union_left⟩
  · rintro ⟨hc,hp⟩
    have h : M \ tile p ⊆ univ \ tile p :=
      fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    have hsize : (M \ tile p).card = k := by rw [card_sdiff_of_subset hp,size_tile,hc];omega
    refine mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨h,hsize⟩,?_⟩
    ext s
    simp only [mem_union,mem_sdiff]
    exact ⟨fun he => he.elim (fun h => hp h) And.left,
      fun he => or_iff_not_imp_left.mpr fun h => ⟨he,h⟩⟩

theorem supersets_count (p : Key) (k : ℕ) : (supersets p k).card = Nat.choose 48 k := by
  have diff {T : Finset H} (h : T ∈ powersetCard k (univ \ tile p)) :
      (tile p ∪ T) \ tile p = T := by
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun e => e.1.resolve_left e.2, fun e =>
      ⟨Or.inr e,(mem_sdiff.mp ((mem_powersetCard.mp h).1 e)).2⟩⟩
  have hi : Set.InjOn (fun T => tile p ∪ T) ↑(powersetCard k (univ \ tile p)) :=
    fun _ ha _ hb he => (diff ha).symm.trans
      ((congrArg (fun S => S \ tile p) he).trans (diff hb))
  have hn : (univ \ tile p).card = 48 := by
    rw [card_sdiff_of_subset (subset_univ _),size_tile];simp [H]
  rw [supersets,card_image_of_injOn hi,card_powersetCard,hn]

/-- For sizes 16 through 19, all failures have a unique minimum core. -/
theorem failure_count {k : ℕ} (hk : k ≤ 3) :
    (failures (16+k)).card = 284 * Nat.choose 48 k := by
  have he : failures (16+k) = univ.biUnion (fun p => supersets p k) := by
    ext M
    simp only [mem_failures,mem_biUnion,mem_univ,true_and,mem_supersets]
    constructor
    · rintro ⟨hm,hf⟩
      obtain ⟨p,hp⟩ := (hidden_tile (show M.card ≤ 19 by omega)).mp hf
      exact ⟨p,hm,hp⟩
    · rintro ⟨p,hm,hp⟩
      exact ⟨hm,(hidden_tile (by omega : M.card ≤ 19)).mpr ⟨p,hp⟩⟩
  have dis : (↑(univ : Finset Key) : Set Key).PairwiseDisjoint (fun p => supersets p k) := by
    intro p _ q _ hne
    refine disjoint_left.mpr fun M hp hq => ?_
    obtain ⟨hm,hi⟩ := (mem_supersets M p k).mp hp
    exact hne (isolated_tile (by omega : M.card ≤ 23) hi ((mem_supersets M q k).mp hq).2)
  rw [he,card_biUnion dis]
  simp [supersets_count,Key,Index71]

theorem new_counts :
    (failures 18).card = 320352 ∧ (failures 19).card = 4912064 := by
  constructor
  · exact (failure_count (k:=2) (by decide)).trans (by decide)
  · exact (failure_count (k:=3) (by decide)).trans (by decide)

end AegisOmega.Transfer
