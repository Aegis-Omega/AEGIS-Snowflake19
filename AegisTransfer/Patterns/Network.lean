/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Separation

/-! Reuse the prime laws, with no dependence on the choice of erasures after encoding. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 400000
set_option maxRecDepth 22000

open Matrix Filter Contrast AegisOmega.KernelMean.Packet.Dyadic
open scoped ComplexOrder

/-- The exception set uses all complex inputs on a single block. The physical
collision in the theorem below is witnessed separately on density matrices. -/
theorem finite_exceptions {M : Finset H} (hm : Separates M) :
    ∃ E : Finset ℝ, E.card ≤ 42 ∧ (∀ c : ℝ, c ∈ E ↔ 0 < c ∧ c ≤ 1 ∧ ¬Regular M c) ∧
      (M.card ≤ 21 → E = ∅) ∧ (683/2048:ℝ) ∉ E ∧
      (∀ c ∈ E, IsAlgebraic ℤ c) := by
  obtain ⟨E,he,he'⟩ := Response.exceptions hm
  have equ (c : ℝ) : c ∈ E ↔ 0 < c ∧ c ≤ 1 ∧ ¬Regular M c := by
    rw [he',Regular,← Response.exact_rank,not_ne_iff]
    refine ⟨fun e => ⟨e.1,e.2.1.le,e.2.2⟩,fun e => ⟨e.1,lt_of_le_of_ne e.2.1 ?_,e.2.2⟩⟩
    rintro rfl
    exact Response.at_full hm (by simpa only [Complex.ofReal_one] using e.2.2)
  refine ⟨E,he,equ,?_,?_,?_⟩
  · intro hs
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨h0,h1,hno⟩ := (equ c).mp hc
    exact hno (transfer_rank hs hm h0 h1 true)
  · exact fun h => Response.dyadic hm ((he' _).mp h).2.2
  · intro c hc
    by_contra hn
    exact Response.generic hm hn ((he' c).mp hc).2.2

theorem simultaneous {D : Type*} [Fintype D] [DecidableEq D]
    {ε : ℝ} {r U : ℕ} {T : Finset ℕ} (h : SnowflakeReadout D ε r U T)
    (F : Finset ℕ) (hF : (F.card:ℝ) ≤ (49/100) * (fullWindow ε U).card)
    (p₀ : Pick r) (ρ : Matrix (L × D) (L × D) ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ a : PairLaws D,
      (∀ b i j, legal (T \ F) (witnessCount ε U - F.card) (a b i j)) ∧
      let C := raw (T \ F) a r p₀ ∅
      let Y := C * Cᴴ
      Y = encodeJoint thin ∅ ρ ∧ Y.PosSemidef ∧ Y.trace = 1 ∧
      ∀ M : Finset H, Separates M → ∀ b : Bool,
        Identifies b M (683/2048) (receive b M (683/2048) Y) ρ ∧
        ∀ c : ℝ, 0 < c → c ≤ 1 →
          (b = true → M.card ≤ 21 ∨ Regular M c) → Identifies b M c (receive b M c Y) ρ := by
  obtain ⟨a,ha,hy,hy',ht',hk⟩ := h F hF p₀ ρ hp ht
  refine ⟨a,ha,hy,hy',ht',fun M hm b => ⟨?_,?_⟩⟩
  · rw [hy]
    exact uniform_recovery M hm b hp ht
  intro c hc hc1 hreg
  by_cases hs : M.card ≤ 21
  · exact hk M hs hm b c hc hc1
  rw [hy]
  exact recover_regular hm hc hc1 b (fun he => (hreg he).resolve_left hs) hp ht

end AegisOmega.Transfer

