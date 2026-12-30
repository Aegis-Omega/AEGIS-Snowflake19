/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Exposed

/-! The Parseval identity converts the local difference bound into a gap in
support sizes. The old table is used only for the minimal 16-point supports. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 380000
set_option maxRecDepth 22000

open Stars

theorem submask_loss {M B : Finset H} (h : B ⊆ M) (hn : ¬ Separates B) :
    ¬ Separates M := by
  intro hs
  exact hn fun z hz h0 => hs z hz fun i hi => h0 i (fun e => hi (h e))

theorem int_word (n : L → ℤ) : Word (fun s => (zband n s : ℂ)) := by
  have h := cast_word (fun x => (n x:ℝ))
  simpa only [← zband_cast,Complex.ofReal_intCast] using h

theorem reduced_support {M : Finset H} (hc : M.card ≤ 19) (hn : ¬ Separates M) :
    ∃ S ⊆ M, S.card = 16 ∧ ¬ Separates S := by
  obtain ⟨n,h0,G,_,hs,hg⟩ := sparse_integer_bound (show M.card ≤ 23 by omega) hn
  let S := marked (zband n)
  have sub : S ⊆ M := by
    intro s he
    by_contra ho
    exact mem_marked.mp he (h0 _ ho)
  have bound := (card_le_card sub).trans hc
  have h19 : count (zband n) ≤ 19 := by rw [count_support];exact bound
  have hh := all_steps h19 (show 13 ≤ G.card by omega) hg
  have len : 16 * (S.card:ℤ) = 64 * cost19 n := by
    rw [← integral_parseval]
    calc
      _ = ∑ _ ∈ S, (16:ℤ) := by simp [mul_comm]
      _ = ∑ s ∈ S, zband n s ^ 2 := by
        refine sum_congr rfl fun s h => ?_
        rcases (hh s).resolve_left (mem_marked.mp h) with hv|hv <;> norm_num [hv]
      _ = ∑ s, zband n s ^ 2 := by
        refine sum_subset (subset_univ _) fun s _ h => ?_
        have hz : zband n s = 0 := Classical.byContradiction fun he => h (mem_marked.mpr he)
        rw [hz]; norm_num
  have loss : ¬Separates S := by
    intro h
    obtain ⟨s,he⟩ := card_pos.mp (show 0 < G.card by omega)
    have hz := h _ (int_word n) (fun t ht => by
      have hz : zband n t = 0 := Classical.byContradiction fun h1 => ht (mem_marked.mpr h1)
      rw [hz,Int.cast_zero]) s
    have : zband n s = 0 := by exact_mod_cast hz
    rcases hg s he with h1|h1 <;> omega
  have lower : 16 ≤ S.card := by
    by_contra! h
    exact loss (small_separates (by omega))
  exact ⟨S,sub,by omega,loss⟩

/-- On at most 19 sites, every failure hides a full tile and conversely. -/
theorem hidden_tile {M : Finset H} (hc : M.card ≤ 19) :
    ¬ Separates M ↔ ∃ p : Key, tile p ⊆ M := by
  constructor
  · intro hn
    obtain ⟨S,hS,hs,hf⟩ := reduced_support hc hn
    have size : S.card ≤ 17 := by omega
    rw [loss_iff_four size,four_iff_tile size] at hf
    obtain ⟨p,hp⟩ := hf
    exact ⟨p,hp.trans hS⟩
  · rintro ⟨p,hp⟩
    apply submask_loss hp
    have size : (tile p).card ≤ 17 := by rw [size_tile];decide
    rw [loss_iff_four size,four_iff_tile size]
    exact ⟨p,Subset.rfl⟩

theorem four19 {M : Finset H} (hc : M.card ≤ 19) : ¬Separates M ↔ FourLost M := by
  refine ⟨fun hn => ?_,loss_of_pattern⟩
  obtain ⟨p,hp⟩ := (hidden_tile hc).mp hn
  obtain ⟨u,hu⟩ := tile_is_pattern p
  exact ⟨entries p.1,(checked_quartets p.1).1,u,by rwa [hu]⟩

/-- The support statement for complex words themselves. Any second nonzero
word on the same mask has the same support by the two-word bound. -/
theorem support_gap {z : H → ℂ} (hw : Word z) (hne : ∃ s, z s ≠ 0)
    (hc : (loc z).card ≤ 19) : (loc z).card = 16 := by
  have hz : ∀ i ∉ loc z, z i = 0 := fun _ hi => Classical.byContradiction fun e => hi (mem_loc.mpr e)
  have hn : ¬ Separates (loc z) := by
    obtain ⟨s,hs⟩ := hne
    exact fun h => hs (h z hw hz s)
  obtain ⟨S,hS,hcard,hf⟩ := reduced_support hc hn
  unfold Separates at hf
  push Not at hf
  obtain ⟨w,hw',hn',s,hs⟩ := hf
  have eq : loc z ⊆ S := by
    intro i hi
    by_contra h
    have he := proportional23 (S:=loc z) (by omega) hw hw' hz
      (fun t ht => hn' t (fun e => ht (hS e))) i s
    rw [hn' i h,mul_zero] at he
    exact mul_ne_zero (mem_loc.mp hi) hs he
  rw [Subset.antisymm eq hS,hcard]

end AegisOmega.Transfer
