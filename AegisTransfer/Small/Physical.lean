/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Cancellation
public import AegisTransfer.Small.Alignment
public import AegisTransfer.Patterns.Realizes

/-! The actual walk detects every quiet block on any separating mask with up to 25 erasures. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


open Profiles Contrast

theorem full25 {M : Finset H} (hm : Separates M) (hc : M.card ≤ 25)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : Detects M (walk c 6) := by
  by_cases hp : UniquePivot M
  · exact (profile_of_unique hp hm (walk_homogeneous c 6)).mpr (walk_sees M hc0.le hc1 6)
  obtain ⟨t,r,ht,h,hall⟩ := aligned hc hp
  obtain ⟨P,w,hw⟩ := choose_frame M
  have pc := pivot_size hc (fun i => (hw.1 i).mp)
  have sc : (M ∪ P).card ≤ 28 := (card_union_le _ _).trans (by omega)
  have confined_all (i : H) (hi : i ∈ P) : confined (w i) r t := hall _ _ (hw.2 i hi).1
  rw [all_profiles hm hw]
  intro a ha i hi
  let d := fun s => Profiles.assemble P w a s s
  have h0 : confined d r t ∧ spectrum d t :=
    square_spectrum (fun j hj => (hw.2 j hj).1.2.2.1) confined_all a
  have hy (s : H) (hs : s ∉ M) : walk c 6 d s = 0 := ha s hs
  have hy' := confine_walk h0.1 h0.2 h hy
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card
    (show (M ∪ P).card < (side r t).card by rw [side_card r ht];omega)
  obtain ⟨hb0,hb1⟩ := not_or.mp (mt mem_union.mpr hb')
  have db : d b = 0 := (on_rectangle hw a hb0 hb0).trans
    (ite_eq_right fun he => hb1 he.2)
  have hz := (hw.2 i hi).1.1
  have hd : d i = 0 := no_extra ht h0.1 h0.2 hc0 hy' hb db (hy _ hb0) _ (ha i hz)
  exact ((on_rectangle hw a hz hz).trans (ite_eq_left ⟨rfl,hi⟩)).symm.trans hd

theorem injective25 {M : Finset H} (hm : Separates M) (hc : M.card ≤ 25)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (b : Bool)
    {D : Type*} [Fintype D] [DecidableEq D] :
    Function.Injective (fun ρ : Matrix (L × D) (L × D) ℂ => reading b M ρ c) :=
  universal_receive hm hc0.ne' b fun _ => full25 hm hc hc0 hc1

theorem collision25 {M : Finset H} (hc : M.card ≤ 25)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (b : Bool) :
    Collision thin b M c ↔ ¬Separates M := by
  refine ⟨?_,fun hf => scalar_obstruction hf b hc0⟩
  rintro ⟨ρ,σ,_,_,_,_,hne,he⟩ hm
  exact hne (injective25 hm hc hc0 hc1 b he)

end AegisOmega.Transfer.Small
