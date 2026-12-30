/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Limits

/-! Main theorem. The same arithmetic laws support either evolution and
all admissible erasure sets. The survival threshold and the least
Walsh-mode contrast have matching converses in this column model. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Filter Finset Matrix AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder
set_option maxHeartbeats 950000

def ChannelTransfer (D : Type*) [Fintype D] [DecidableEq D] (ε : ℝ)
    (r U : ℕ) (T : Finset ℕ) : Prop :=
  ∀ F : Finset ℕ, (F.card : ℝ) ≤ (49/100) * (fullWindow ε U).card →
  ∀ (p₀ : Pick r) (ρ : Matrix (L × D) (L × D) ℂ), ρ.PosSemidef → ρ.trace = 1 →
  ∃ a : PairLaws D,
    (∀ b i j, legal (T \ F) (witnessCount ε U - F.card) (a b i j)) ∧
    let C := raw (T \ F) a r p₀ ∅
    let Y := C * Cᴴ
    Y = encodeJoint thin ∅ ρ ∧ Y.PosSemidef ∧ Y.trace = 1 ∧
    ∀ (M : Finset H) (hm : M.card ≤ 15) (c : ℝ), 0 < c → c ≤ 1 →
      undo M hm c (receive false M c Y) = ρ ∧
      (∀ s i j, receive true M c Y (s,i) (s,j) = receive false M c Y (s,i) (s,j)) ∧
      ∀ b : Bool, Identifies b M c (receive b M c Y) ρ

theorem channels_of_transfer {D : Type*} [Fintype D] [DecidableEq D] {ε η : ℝ}
    {r U : ℕ} {T : Finset ℕ} (h : TransferOn D ε η r U T) :
    ChannelTransfer D ε r U T := by
  intro F hF p₀ ρ hp ht
  obtain ⟨a,ha,had⟩ := h F hF p₀ ρ hp ht
  have h0 := (had ∅ (by simp)).1
  refine ⟨a,ha,?_⟩
  dsimp only
  rw [h0]
  refine ⟨rfl,hp.mul_mul_conjTranspose_same _,?_,?_⟩
  · exact (lift_trace _ (extend_iso _ (frame_iso thin_injective) D) ρ).trans ht
  · intro M hm c hc hc1
    exact ⟨undo_observed hm hc.ne' ρ,receive_same M c _,
      fun b => receive_state b hm hc hc1 hp ht⟩

/-- The order of the two eventual quantifiers is intentional.
The 49% bound refers to the entire original prime window. -/
theorem prime_channels.{v} {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ U : ℕ in atTop,
      ∃ T : Finset ℕ, T ⊆ fullWindow ε U ∧
        (49/100 : ℝ) * (fullWindow ε U).card < (T.card:ℝ) ∧
        (∀ d ∈ T, d.Prime ∧ U < d ∧ (d:ℝ) ≤ (U:ℝ)^(2+ε) ∧ d % 18480 = 9239) ∧
        Protected ε (η/86) r U T ∧
        ∀ (D : Type v) [Fintype D] [DecidableEq D],
          ChannelTransfer D ε r U T ∧ TransferOn D ε η r U T ∧
          Realizes D ε (η/86/16) r U T := by
  filter_upwards [prime_transfer.{v} he hη] with r hr
  filter_upwards [hr] with U hU
  obtain ⟨T,hT,hc,hp,hw,hu⟩ := hU
  exact ⟨T,hT,hc,hp,hw,fun D _ _ => ⟨channels_of_transfer (hu D).1,hu D⟩⟩

/-- Joint optimality in the stated Walsh-column class. -/
theorem simultaneous_optimum :
    (∀ b : Bool, ∀ M : Finset H, M.card ≤ 15 →
      ∀ c : ℝ, 0 < c → c ≤ 1 → ¬ Collision thin b M c) ∧
    (∀ e : L → H, Function.Injective e →
      ∃ M : Finset H, M.card = 16 ∧ ∀ b : Bool, ∀ c : ℝ, 0 < c → Collision e b M c) ∧
    (∀ x y, gapBits thin x y ≤ 4) ∧
    ∀ e : L → H, Function.Injective e → ∃ x y, x ≠ y ∧ gapBits e x y = 4 := by
  refine ⟨?_,fun _ he => sharp_channels he,exact_diameter⟩
  intro b M hm c hc hc1 h
  obtain ⟨ρ,σ,_,_,_,_,hne,he⟩ := h
  exact hne (receive_injective b hm hc hc1 he)

end AegisOmega.Transfer
