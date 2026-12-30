/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Blocks

/-! Exact test for the possible last lost degree of freedom.
No translation invariance or nonnegativity is needed for the test itself. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 1000000

abbrev Mixer := (H → ℂ) → H → ℂ

def pilot (M : Finset H) (s t : H) : ℂ := if t ∈ insert s M then 1 else 0

def Covered (M : Finset H) (T : Mixer) :=
  ∀ s, (∃ z, lone M s z) → ∃ u ∉ M, T (pilot M s) u ≠ 0

def Detects (M : Finset H) (T : Mixer) :=
  ∀ Z, Block Z → Quiet M Z → (∀ u ∉ M, T (fun t => Z t t) u = 0) → ∀ s t, Z s t = 0

def Homogeneous (T : Mixer) :=
  ∀ (a : ℂ) (z : H → ℂ) (s : H), T (fun t => a * z t) s = a * T z s

theorem quiet_empty {M : Finset H} (hm : M.card ≤ 15) {Z : H → H → ℂ}
    (hb : Block Z) (hq : Quiet M Z) (hd : ∀ t ∉ M, Z t t = 0) : ∀ s t, Z s t = 0 := by
  intro s
  apply word_zero (hb.2 s) hm
  intro t ht
  refine word_zero (hb.1 t) hm ?_ s
  intro u hu
  by_cases h : u = t
  · rw [h,hd _ ht]
  · exact hq u hu t ht h

theorem word_multiple {z : H → ℂ} (hz : Word z) (a : ℂ) : Word (fun i => a * z i) := by
  simpa using word_mul_sub hz hz a 0

theorem lone_square {M : Finset H} (hm : M.card ≤ 15) {s : H} {z : H → ℂ}
    (hz : lone M s z) :
    ∀ t : H, z t * z t = z s * z s * pilot M s t := by
  intro t
  by_cases ht : t ∈ M
  · rw [pilot,ite_eq_left (mem_insert_of_mem ht),mul_one]
    rcases (lone_signs hm hz).2 t ht with h|h
    · rw [h]
    · rw [h,neg_mul_neg]
  · by_cases h : t = s
    · simp [h,pilot]
    · simp [hz.2.2.2 t ht h,pilot,ht,h]

/-- Exactly one test pattern is needed when a singleton is possible.
When no singleton can occur, no diagonal data is needed. -/
theorem detects_iff {M : Finset H} (hm : M.card ≤ 15) {T : Mixer} (hT : Homogeneous T) :
    Detects M T ↔ Covered M T := by
  constructor
  · intro he s h
    obtain ⟨z,hz⟩ := h
    by_contra! hn
    let Z := fun x y => z x * z y
    have hb : Block Z := by
      refine ⟨fun t => ?_, fun t => word_multiple hz.2.2.1 (z t)⟩
      simpa only [Z,mul_comm] using word_multiple hz.2.2.1 (z t)
    have hq : Quiet M Z := by
      intro x hx y hy hxy
      by_cases hxs : x = s
      · subst x
        exact mul_eq_zero_of_right _ (hz.2.2.2 _ hy (Ne.symm hxy))
      · exact mul_eq_zero_of_left (hz.2.2.2 _ hx hxs) _
    have h0 (u : H) (hu : u ∉ M) : T (fun t => Z t t) u = 0 := by
      have he : (fun t => Z t t) = (fun t => z s * z s * pilot M s t) := funext (lone_square hm hz)
      rw [he,hT,hn u hu,mul_zero]
    exact mul_ne_zero hz.2.1 hz.2.1 (he Z hb hq h0 s s)
  · intro hc Z hb hq h0
    apply quiet_empty hm hb hq
    intro s hs
    by_contra hne
    have hL : lone M s (Z s) := ⟨hs,hne,hb.2 s,fun j hj h => hq s hs j hj (Ne.symm h)⟩
    obtain ⟨u,hu,hneq⟩ := hc s ⟨_,hL⟩
    have he : (fun t => Z t t) = (fun t => Z s s * pilot M s t) := by
      funext t
      rw [forced_diagonal hm hb hq hs hne,pilot,mul_ite,mul_one,mul_zero]
    specialize h0 u hu
    rw [he,hT] at h0
    exact mul_ne_zero hne hneq h0

/-- Fourteen deletions leave every column recoverable without its diagonal. -/
theorem no_diagonal_needed {M : Finset H} (hm : M.card ≤ 14) {Z : H → H → ℂ}
    (hb : Block Z) (hq : Quiet M Z) : ∀ s t, Z s t = 0 := by
  have hm' : M.card ≤ 15 := by omega
  apply quiet_empty hm' hb hq
  intro s hs
  by_contra hne
  have hL : lone M s (Z s) := ⟨hs,hne,hb.2 s,fun j hj h => hq s hs j hj (Ne.symm h)⟩
  have hf := (lone_signs hm' hL).1
  omega

end AegisOmega.Transfer
