/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Reading
public import AegisTransfer.Result

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

open Filter AegisOmega.KernelMean.Packet.Dyadic

/-- A distribution for each real or imaginary slice of the density factor.
The same distributions work before the choice of mask, lift or contrast. -/
def SnowflakeReadout (D : Type*) [Fintype D] [DecidableEq D]
    (ε : ℝ) (r U : ℕ) (T : Finset ℕ) : Prop :=
  ∀ F : Finset ℕ, (F.card:ℝ) ≤ (49/100) * (fullWindow ε U).card →
  ∀ (p₀ : Pick r) (ρ : Matrix (L × D) (L × D) ℂ), ρ.PosSemidef → ρ.trace = 1 →
  ∃ a : PairLaws D,
    (∀ b i j, legal (T \ F) (witnessCount ε U - F.card) (a b i j)) ∧
    let C := raw (T \ F) a r p₀ ∅
    let Y := C * Cᴴ
    Y = encodeJoint thin ∅ ρ ∧ Y.PosSemidef ∧ Y.trace = 1 ∧
    ∀ M : Finset H, M.card ≤ 21 → Separates M →
      ∀ (b : Bool) (c : ℝ), 0 < c → c ≤ 1 → Identifies b M c (receive b M c Y) ρ

theorem readout_of_channels {D : Type*} [Fintype D] [DecidableEq D]
    {ε : ℝ} {r U : ℕ} {T : Finset ℕ} (h : ChannelTransfer D ε r U T) :
    SnowflakeReadout D ε r U T := by
  intro F hf p₀ ρ hp ht
  obtain ⟨a,ha,hy,hpos,ht',_⟩ := h F hf p₀ ρ hp ht
  refine ⟨a,ha,hy,hpos,ht',?_⟩
  intro M hm hu b c hc hc1
  rw [hy]
  exact usable_state hm hu b hc hc1 hp ht

/-- Arithmetic realization and complete finite classification.
The initial 49% refers to primes. The other counts refer to masks after evolution.
Neither the bad sets nor the rank test depends on the arithmetic parameters. -/
theorem prime_snowflake.{v} {ε : ℝ} (he : 0 < ε) :
    bad16.card = 284 ∧ bad17.card = 13632 ∧
    (∀ M : Finset H, M.card ≤ 21 →
      ∀ (b : Bool) (c : ℝ), 0 < c → c ≤ 1 → (Collision thin b M c ↔ ¬ Separates M)) ∧
    ∀ᶠ r : ℕ in atTop, ∀ᶠ U : ℕ in atTop,
      ∃ T : Finset ℕ, T ⊆ fullWindow ε U ∧
        (49/100:ℝ) * (fullWindow ε U).card < (T.card:ℝ) ∧
        (∀ d ∈ T, d.Prime ∧ U < d ∧ (d:ℝ) ≤ (U:ℝ)^(2+ε) ∧ d % 18480 = 9239) ∧
        ∀ (D : Type v) [Fintype D] [DecidableEq D], SnowflakeReadout D ε r U T := by
  refine ⟨bad16_card,bad17_card,fun M hm b c => collision_iff hm b (c := c),?_⟩
  · filter_upwards [prime_channels.{v} he zero_lt_one] with r hr
    filter_upwards [hr] with U hU
    obtain ⟨T,hT,hc,hp,_,hd⟩ := hU
    exact ⟨T,hT,hc,hp,fun D _ _ => readout_of_channels (hd D).1⟩

end AegisOmega.Transfer
