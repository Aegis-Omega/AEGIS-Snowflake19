/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.Flag

/-! A physical interpretation of the exact profile test and all exceptional contrasts. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.PhysicalCriterion
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {M : Finset H} {c : ℝ}

theorem physical_profiles (M : Finset H) (hm : Separates M) :
    ∃ (P : Finset H) (w : H → H → ℂ), ProfileFrame M P w ∧ P.card ≤ 19 ∧
      ∀ c : ℝ, 0 < c → c ≤ 1 →
        (conditioned M c ↔ Resolves M P w (walk c 6)) ∧
        (rawBit M c ↔ Resolves M P w (walk c 6)) ∧
        (Regular M c ↔ Resolves M P w (walk c 6)) := by
  obtain ⟨P,w,hf,hp,_,hr⟩ := Profiles.simultaneous_profiles M hm
  refine ⟨P,w,hf,hp,fun d hd h1 => ?_⟩
  have eq := hr d hd.ne'
  exact ⟨(conditioned_iff hm hd h1).trans eq,(rawBit_iff _ _).trans eq,eq⟩

theorem bit_pair (hn : ¬Regular M c) :
    ∃ A B : Tagged, A.PosSemidef ∧ B.PosSemidef ∧ A.trace = 1 ∧ B.trace = 1 ∧
      A ≠ B ∧ reading true M A c = reading true M B c := by
  have h := mt (rawBit_iff M c).mp hn
  unfold rawBit at h
  push Not at h
  obtain ⟨A,B,hp,hq,ha,hb,he,hne⟩ := h
  exact ⟨A,B,hp,hq,ha,hb,hne,he⟩

theorem unit_pair (hm : Separates M) (hc : 0 < c) (hc1 : c ≤ 1) (hn : ¬Regular M c) :
    ∃ A B : Single, A.PosSemidef ∧ B.PosSemidef ∧ A.trace = 1 ∧ B.trace = 1 ∧
      A ≠ B ∧ normalized (reading true M A c) = normalized (reading true M B c) := by
  have h := mt (conditioned_iff hm hc hc1).mp hn
  unfold conditioned at h
  push Not at h
  obtain ⟨A,B,hp,hq,ha,hb,he,hne⟩ := h
  exact ⟨A,B,hp,hq,ha,hb,hne,he⟩

theorem physical_exceptions (hm : Separates M) :
    ∃ E : Finset ℝ, E.card ≤ 42 ∧ (683/2048:ℝ) ∉ E ∧ (M.card ≤ 21 → E = ∅) ∧
      (∀ c ∈ E, IsAlgebraic ℤ c) ∧
      (∀ c, c ∈ E ↔ 0 < c ∧ c ≤ 1 ∧ ¬conditioned M c) ∧
      ∀ c, c ∈ E ↔ 0 < c ∧ c ≤ 1 ∧ ¬rawBit M c := by
  obtain ⟨E,hE,h,h21,hb,hi⟩ := finite_exceptions hm
  refine ⟨E,hE,hb,h21,hi,fun d => ?_,fun d => ?_⟩
  · rw [h]
    exact ⟨fun ⟨a,b,e⟩ => ⟨a,b,mt (conditioned_iff hm a b).mp e⟩,
      fun ⟨a,b,e⟩ => ⟨a,b,mt (conditioned_iff hm a b).mpr e⟩⟩
  · rw [h,rawBit_iff]

end AegisOmega.Transfer.PhysicalCriterion
