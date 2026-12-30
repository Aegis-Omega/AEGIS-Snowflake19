/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Core

/-! The complete count up to the first possible overlap, including every complex coefficient choice. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

/-- Each mask of at most 23 erasures contains at most one minimal obstruction. -/
theorem unique_core (M : Finset H) (hc : M.card ≤ 23) :
    ¬Separates M ↔ ∃! S : Finset H,
      S ⊆ M ∧ ¬Separates S ∧ ∀ T : Finset H, T ⊂ S → Separates T := by
  constructor
  · intro h
    obtain ⟨U,hu,hU⟩ := every_loss h
    refine ⟨U,⟨hU,(minimality ((card_le_card hU).trans hc)).mp hu⟩,?_⟩
    rintro T ⟨ht,hm⟩
    exact same_support ((minimality ((card_le_card ht).trans hc)).mpr hm) hu ht hU hc
  · rintro ⟨S,⟨hs,hn,_⟩,_⟩
    exact submask_loss hs hn

theorem minimal_twenty : ∃ C : Finset (Finset H), C.card = 912 ∧
    ∀ S, S ∈ C ↔ S.card = 20 ∧ ¬Separates S ∧ ∀ T : Finset H, T ⊂ S → Separates T := by
  refine ⟨twenty,twenty_count,fun S => ?_⟩
  constructor
  · intro h
    obtain ⟨hr,_,hc⟩ := twenty_exact.mp h
    exact ⟨twenty_size h,(minimality hc).mp hr⟩
  · rintro ⟨hc,hm⟩
    exact twenty_exact.mpr ⟨(minimality (by omega)).mpr hm,by omega,by omega⟩

def extend (k : ℕ) (S : Finset H) :=
  (powersetCard (k - S.card) (univ \ S)).image (fun T => S ∪ T)

theorem mem_extend {k : ℕ} {S M : Finset H} (h : S.card ≤ k) :
    M ∈ extend k S ↔ M.card = k ∧ S ⊆ M := by
  rw [extend,mem_image]
  constructor
  · rintro ⟨T,ht,rfl⟩
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp ht
    have hd : Disjoint S T := disjoint_left.mpr fun _ hs ht' => (mem_sdiff.mp (h1 ht')).2 hs
    refine ⟨?_,subset_union_left⟩
    rw [card_union_of_disjoint hd,h2]
    omega
  · rintro ⟨hc,hs⟩
    refine ⟨M \ S,mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,?_⟩,?_⟩
    · rw [card_sdiff_of_subset hs,hc]
    · ext t
      simp only [mem_union,mem_sdiff]
      exact ⟨fun he => he.elim (fun a => hs a) And.left,
        fun ht => or_iff_not_imp_left.mpr fun hn => ⟨ht,hn⟩⟩

theorem extend_cardinality (k : ℕ) (S : Finset H) :
    (extend k S).card = Nat.choose (64-S.card) (k-S.card) := by
  have hh {T : Finset H} (ht : T ∈ powersetCard (k - S.card) (univ \ S)) :
      (S ∪ T) \ S = T := by
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun h =>
      ⟨Or.inr h,(mem_sdiff.mp ((mem_powersetCard.mp ht).1 h)).2⟩⟩
  have hi : Set.InjOn (fun T => S ∪ T) ↑(powersetCard (k - S.card) (univ \ S)) :=
    fun _ ha _ hb he => (hh ha).symm.trans
      ((congrArg (fun T => T \ S) he).trans (hh hb))
  rw [extend,card_image_of_injOn hi,card_powersetCard,card_sdiff_of_subset (subset_univ _)]
  simp [H]

theorem exact_coverage {k : ℕ} (h0 : 20 ≤ k) (hk : k ≤ 23) :
    failures k = (bad16 ∪ twenty).biUnion (extend k) := by
  ext M
  rw [mem_failures,mem_biUnion]
  constructor
  · rintro ⟨hc,hn⟩
    obtain ⟨U,hr,hu⟩ := every_loss hn
    have hh : U.card ≤ k := (card_le_card hu).trans hc.le
    refine ⟨U,mem_union.mpr ?_,(mem_extend hh).mpr ⟨hc,hu⟩⟩
    have hw := hr
    obtain ⟨z,hz,he,rfl⟩ := hw
    rcases either_size hz he (hh.trans hk) with h|h
    · exact Or.inl (sixteen_exact.mpr ⟨hr,h⟩)
    · exact Or.inr (twenty_exact.mpr ⟨hr,by omega,by omega⟩)
  · rintro ⟨U,hU,hM⟩
    have hh : Realized U ∧ U.card ≤ k := by
      rcases mem_union.mp hU with h|h
      · exact ⟨(sixteen_exact.mp h).1,by rw [(sixteen_exact.mp h).2];omega⟩
      · exact ⟨(twenty_exact.mp h).1,by rw [twenty_size h];omega⟩
    obtain ⟨he,hs⟩ := (mem_extend hh.2).mp hM
    exact ⟨he,submask_loss hs (collisions hh.1)⟩

theorem all_counts (k : ℕ) (hk : k ≤ 3) :
    (failures (20+k)).card = 284 * Nat.choose 48 (4+k) + 912 * Nat.choose 44 k := by
  have h (S : Finset H) (hs : S ∈ bad16 ∪ twenty) : Realized S ∧ S.card ≤ 20+k := by
    rcases mem_union.mp hs with ht|ht
    · exact ⟨(sixteen_exact.mp ht).1,by rw [(sixteen_exact.mp ht).2];omega⟩
    · exact ⟨(twenty_exact.mp ht).1,by rw [twenty_size ht];omega⟩
  have hd : (↑(bad16 ∪ twenty) : Set (Finset H)).PairwiseDisjoint (extend (20+k)) := by
    intro S hS T hT hne
    refine disjoint_left.mpr fun M hs ht => ?_
    obtain ⟨hm,h1⟩ := (mem_extend (h S hS).2).mp hs
    obtain ⟨_,h2⟩ := (mem_extend (h T hT).2).mp ht
    exact hne (same_support (h S hS).1 (h T hT).1 h1 h2 (by omega))
  have hdis : Disjoint bad16 twenty := by
    refine disjoint_left.mpr fun U hs ht => ?_
    have := (sixteen_exact.mp hs).2
    have := twenty_size ht
    omega
  rw [exact_coverage (by omega) (by omega),card_biUnion hd,sum_union hdis]
  have ha : ∑ S ∈ bad16, (extend (20+k) S).card = ∑ _ ∈ bad16, Nat.choose 48 (4+k) := by
    refine sum_congr rfl fun S hS => ?_
    rw [extend_cardinality,(sixteen_exact.mp hS).2,show 20+k-16=4+k by omega]
  have hb : ∑ S ∈ twenty, (extend (20+k) S).card = ∑ _ ∈ twenty, Nat.choose 44 k := by
    refine sum_congr rfl fun S hS => ?_
    rw [extend_cardinality,twenty_size hS,show 20+k-20=k by omega]
  rw [ha,hb,sum_const,sum_const,bad16_card,twenty_count,smul_eq_mul,smul_eq_mul]

end AegisOmega.Transfer.Small
