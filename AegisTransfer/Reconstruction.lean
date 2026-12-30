/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Quadrature

/-! Prime–Walsh → Abjad/Snowflake → Bagua → a coherent joint state.
The mask coordinate s refers to the observed row wireT s in the original
H64 order. wireT is a permutation. No lost row enters the raw matrix. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix Filter AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1200000

def TransferOn (D : Type*) [Fintype D] [DecidableEq D] (ε η : ℝ)
    (r U : ℕ) (T : Finset ℕ) : Prop :=
  ∀ F : Finset ℕ, (F.card : ℝ) ≤ (49/100) * (fullWindow ε U).card →
  ∀ (p₀ : Pick r) (ρ : Matrix (L × D) (L × D) ℂ), ρ.PosSemidef → ρ.trace = 1 →
  ∃ a : PairLaws D,
    (∀ b i j, legal (T \ F) (witnessCount ε U - F.card) (a b i j)) ∧
    ∀ (M : Finset H) (hm : M.card ≤ 15),
      let C := raw (T \ F) a r p₀ M
      let Y := C * Cᴴ
      Y = encodeJoint thin M ρ ∧
      rebuildJoint M hm Y = ρ ∧ 0 < Y.trace ∧ Y.trace ≤ 1 ∧
      (normalized Y).PosSemidef ∧ (normalized Y).trace = 1 ∧
      normalized (rebuildJoint M hm (normalized Y)) = ρ ∧
      ∀ p : Pick r,
        let B := repaired (T \ F) a r p M hm
        let Z := B * Bᴴ
        Z.PosSemidef ∧
        (∀ i j, ‖Z i j - ρ i j‖ ≤ (Fintype.card (L × D):ℝ) * (η * (2 + η))) ∧
        ∀ b : Bool, let P := branch b Z
                    P.trace = Z.trace / 2 ∧
                    pullOp (extendBy (half b) D) ((2:ℂ) • P) = Z

theorem transfer_of_protected {ε η : ℝ} {r U : ℕ} {T : Finset ℕ}
    (hη : 0 < η) (h : Protected ε (η/86) r U T)
    (D : Type*) [Fintype D] [DecidableEq D] : TransferOn D ε η r U T := by
  intro F hF p₀ ρ hp ht
  obtain ⟨B,hB,h1⟩ := density_factor ρ hp ht
  have hl (b : Bool) (i : D) (j : L × D) :=
    h F hF p₀ (fun x => quad b (B (x,i) j)) (fun x => quad_bound b _ (h1 (x,i) j))
  choose a hw he hs _ using hl
  refine ⟨a,hw,fun M hm => ?_⟩
  let C := raw (T \ F) a r p₀ M
  have hY : C * Cᴴ = encodeJoint thin M ρ := by
    rw [show C = _ from calibrate_raw M B he,conjTranspose_mul,encodeJoint,liftOp,
        ← hB,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  have hr := retained_state hm ρ hp ht
  dsimp only
  rw [hY]
  refine ⟨rfl,joint_recovery hm ρ,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2,fun p => ?_⟩
  let A := repaired (T \ F) a r p M hm
  have hclose (i j : L × D) : ‖A i j - B i j‖ ≤ η := by
    obtain ⟨x,k⟩ := i
    have hc := quadrature_error hm (fun y => B (y,k) j) (feed (T \ F) a r p k j)
      (δ := η/86) (by positivity) (fun b => hs b k j p) x
    exact hc.trans (le_of_eq (by ring))
  refine ⟨posSemidef_self_mul_conjTranspose A, ?_, fun b => recover_branch b _⟩
  intro i j
  have hg := gram_error A B h1 hclose i j
  rw [hB] at hg
  exact hg

/-- Same prime set, all finite reference systems. The column laws are chosen
after prime deletion and before erasure, shared across the allowed cell picks.
No effective polynomial bound on the scales is used or asserted. -/
theorem prime_transfer.{v} {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ U : ℕ in atTop,
      ∃ T : Finset ℕ, T ⊆ fullWindow ε U ∧
        (49/100 : ℝ) * (fullWindow ε U).card < (T.card:ℝ) ∧
        (∀ d ∈ T, d.Prime ∧ U < d ∧ (d:ℝ) ≤ (U:ℝ)^(2+ε) ∧ d % 18480 = 9239) ∧
        Protected ε (η/86) r U T ∧
        ∀ (D : Type v) [Fintype D] [DecidableEq D],
          TransferOn D ε η r U T ∧ Realizes D ε (η/86/16) r U T := by
  filter_upwards [unified.{v} he (show 0 < η/86 by positivity)] with r hr
  filter_upwards [hr] with U hu
  obtain ⟨T,hT,hc,hp,hw,_,hq⟩ := hu
  exact ⟨T,hT,hc,hp,hw,fun D _ _ => ⟨transfer_of_protected hη hw D,hq D⟩⟩

end AegisOmega.Transfer
