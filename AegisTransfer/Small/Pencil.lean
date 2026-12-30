/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Residual

/-! A pencil on at most 27 sites admits a basis from the small-support catalogue. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


def onSet (S : Finset H) (v : L → ℂ) := ∀ s ∉ S, wave v s = 0

theorem edge_nonconstant {S : Finset H} {v : L → ℂ} (hc : S.card < 64)
    (hv : onSet S v) {s : H} (hs : wave v s ≠ 0) : ∃ x, x ≠ 0 ∧ v x ≠ 0 := by
  by_contra! hn
  have he (r : H) : wave v r = v 0 := by
    rw [wave,sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [show thin 0 = 0 by decide]
    · intro x _ hx
      rw [hn x hx,mul_zero]
  have lt : S.card < (univ : Finset H).card := by simpa [H] using hc
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card lt
  exact hs ((he s).trans ((he r).symm.trans (hv _ hr)))

def cancelAt (x : L) (v w : L → ℂ) (y : L) := v x * w y - w x * v y

theorem cancel_eval (x : L) (v w : L → ℂ) (s : H) :
    wave (cancelAt x v w) s = v x * wave w s - w x * wave v s := combine _ _ _ _ _

theorem cancel_on {S : Finset H} {v w : L → ℂ} (hv : onSet S v) (hw : onSet S w)
    (x : L) : onSet S (cancelAt x v w) := by
  intro s hs
  rw [cancel_eval,hv _ hs,hw _ hs,mul_zero,mul_zero,sub_zero]


theorem small_elim {S : Finset H} {v w : L → ℂ} {x : L} (hc : S.card ≤ 27)
    (hv : onSet S v) (hw : onSet S w) (hx : x ≠ 0) (hvx : v x ≠ 0)
    (hn : ∃ s, wave (cancelAt x v w) s ≠ 0) :
    let U := loc (wave (cancelAt x v w))
    Realized U ∧ U ⊆ S ∧ U.card ≤ 22 := by
  let z := cancelAt x v w
  have hz := cancel_on hv hw x
  have h := residual (w:=fun _ : Unit => z) hv (fun _ => hz) hx hvx
    (fun _ => by dsimp [z,cancelAt];ring)
  have he : sites (fun _ : Unit => z) = loc (wave z) := by ext;simp [mem_sites,mem_loc]
  rw [he] at h
  exact ⟨⟨_,⟨_,rfl⟩,hn,rfl⟩,fun s hs => Classical.byContradiction
    fun e => mem_loc.mp hs (hz _ e),show (loc (wave z)).card ≤ 22 by omega⟩

theorem small_basis {S : Finset H} {f g : H → ℂ} {p q : H} (hc : S.card ≤ 27)
    (hf : Word f) (hg : Word g) (h1 : ∀ s ∉ S, f s = 0) (h2 : ∀ s ∉ S, g s = 0)
    (hp : f p ≠ 0) (hq : g q ≠ 0) (hq' : f q = 0) :
    ∃ A B : Finset H, Realized A ∧ Realized B ∧ A.card ≤ 22 ∧ B.card ≤ 22 ∧
      A ∪ B ⊆ S ∧ 24 ≤ (A ∪ B).card ∧ ∀ s ∉ A ∪ B, f s = 0 ∧ g s = 0 := by
  obtain ⟨v,rfl⟩ := hf
  obtain ⟨w,rfl⟩ := hg
  obtain ⟨x,hx,hvx⟩ := edge_nonconstant (by omega) (S:=S) h1 hp
  let u := cancelAt x v w
  have hu : wave u q ≠ 0 := by
    dsimp only [u];rw [cancel_eval,hq',mul_zero,sub_zero];exact mul_ne_zero hvx hq
  have huS := cancel_on h1 h2 x
  obtain ⟨ha,ha',ha''⟩ := small_elim hc h1 h2 hx hvx ⟨q,hu⟩
  obtain ⟨y,hy,huy⟩ := edge_nonconstant (S:=S) (by omega) huS hu
  change u y ≠ 0 at huy
  let z := cancelAt y u v
  have hz : wave z q * wave u p ≠ wave z p * wave u q := by
    dsimp only [z];rw [cancel_eval y u v q,cancel_eval y u v p,hq']
    intro e
    apply mul_ne_zero (mul_ne_zero huy hp) hu
    linear_combination -e
  have hne : ∃ s, wave z s ≠ 0 := by
    by_contra! h
    exact hz (by rw [h q,h p,zero_mul,zero_mul])
  obtain ⟨hb,hb',hb''⟩ := small_elim hc huS h1 hy huy hne
  let U := loc (wave u) ∪ loc (wave z)
  have outside (s : H) (hs : s ∉ U) : wave u s = 0 ∧ wave z s = 0 := by
    simpa [U,mem_loc] using hs
  refine ⟨loc (wave u),loc (wave z),ha,hb,ha'',hb'',union_subset ha' hb',?_,?_⟩
  · change 24 ≤ U.card
    by_contra! e
    exact hz (proportional23 (S:=U) (by omega) ⟨z,rfl⟩ ⟨u,rfl⟩
      (fun s hs => (outside s hs).2) (fun s hs => (outside s hs).1) q p)
  · intro s hs
    obtain ⟨h,h'⟩ := outside s hs
    change wave (cancelAt y u v) s = 0 at h'
    rw [cancel_eval y u v,h,mul_zero,sub_zero] at h'
    have he := (mul_eq_zero.mp h').resolve_left huy
    change wave (cancelAt x v w) s = 0 at h
    rw [cancel_eval x v w,he,mul_zero,sub_zero] at h
    exact ⟨he,(mul_eq_zero.mp h).resolve_left hvx⟩

end AegisOmega.Transfer.Small
