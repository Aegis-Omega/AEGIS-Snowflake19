/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Synthesis

/-! A nonvacuous form of the synthesis theorem. Only the original successive
eventual quantifiers are used. There is no bound asserted on the thresholds. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset Filter AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder MatrixOrder Topology
set_option maxHeartbeats 840000

/-- One concrete calibration always available in the cell. -/
def corner (r : ℕ) : Pick r :=
  fun _ _ => Sum.inl ⟨r^4, le_rfl, Nat.pow_le_pow_left (by omega) _⟩

theorem erase_iff {ε : ℝ} {F : Finset ℕ} {U : ℕ} :
    F.card < witnessCount ε U ↔
    (F.card : ℝ) ≤ 49/100 * (fullWindow ε U).card := by
  rw [witnessCount, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity)]

/-- Both bounds here refer to the *full* arithmetic prime window. -/
theorem prime_tensors.{v} {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ U : ℕ in atTop,
      ∃ T : Finset ℕ, T ⊆ fullWindow ε U ∧
        (49/100 : ℝ) * (fullWindow ε U).card < (T.card:ℝ) ∧
        (∀ d ∈ T, d.Prime ∧ U < d ∧ (d:ℝ) ≤ (U:ℝ)^(2+ε) ∧ d % 18480 = 9239) ∧
        FixedAverages ε ((η/14200000)/2) r U T ∧
        TwoPictures ε (η/14200000) r U T ∧
        ∀ (D : Type v) [Fintype D] [DecidableEq D], Realizes D ε η r U T := by
  obtain ⟨_,δ,_,_,_,_,_,_,hδ,_,_,_,hQ⟩ := h64_tensor.{0,v} he hη
  obtain ⟨_,_,_,_,hx⟩ := hQ 18480 (fun i =>
    Nat.le_of_dvd (by decide) (level_key i).2.1)
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := hx 1 0 1 (1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h] with r hr
  filter_upwards [hr,eventually_ge_atTop 1] with U hu hu1
  obtain ⟨S,hs,_,_,_,_,T,ht,_,hw,hp,hd⟩ := hu Unit ∅ ∅
    (fun _ _ => 0) (by simp [packetSupport]) 1 le_rfl hu1
  have hs' := hs.inside
  have hsub := ht.1.trans hs'
  refine ⟨T,hsub,?_,?_,hw,hp,hd⟩
  · have hpos : (0:ℝ) < (fullWindow ε U).card := by
      exact_mod_cast (card_pos.mpr hs.live).trans_le (card_le_card hs')
    have hc := mul_pos (sub_pos.mpr hδ) hpos
    have hf := hs.fraction
    have ht' := ht.2
    linarith
  · intro d hd'
    obtain ⟨hmem,hdp,hmod⟩ := mem_filter.mp (hsub hd')
    obtain ⟨hlt,hle⟩ := mem_Ioc.mp hmem
    exact ⟨hdp,hlt,(Nat.le_floor_iff (by positivity)).mp hle,hmod⟩

/-- Trace-one positivity is recovered exactly at calibration. Both projected
outputs are genuine states after renormalization. -/
theorem calibrated_branches {D : Type*} [Fintype D] [DecidableEq D]
    {ε η : ℝ} {r U : ℕ} {T F : Finset ℕ} (h : Realizes D ε η r U T)
    (hf : (F.card:ℝ) ≤ 49/100 * (fullWindow ε U).card)
    (ρ : Matrix (L × D) (L × D) ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ a : Laws D,
    (∀ k j, legal (T \ F) (witnessCount ε U - F.card) (a k j)) ∧
    ∀ b : Bool,
      let Y := (2:ℂ) • branch b (synthesis (T \ F) a r (corner r))
      Y.PosSemidef ∧ Y.trace = 1 ∧ pullOp (extendBy (half b) D) Y = ρ := by
  obtain ⟨a,hw,he,_⟩ := h F (erase_iff.mpr hf) (corner r) ρ hp ht
  refine ⟨a,hw,fun b => ?_⟩
  dsimp only
  rw [he,branch_eq]
  obtain ⟨hd,htr,hpos,_⟩ := tensor_reconstruction b D ρ
  exact ⟨hpos hp,htr.trans ht,hd⟩

end AegisOmega.Transfer
