/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Patterns.Network
public import AegisTransfer.Patterns.Realizes

public section
noncomputable section

namespace AegisSubmission
open AegisOmega.Transfer AegisOmega.Transfer.Contrast AegisOmega.KernelMean.Packet.Dyadic
open Finset Matrix Filter
open scoped ComplexOrder
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

/-- A common prime set. After deletion one family of capped laws realizes the
encoded state before any choice of erasure mask, channel or contrast. -/
theorem prime_snowflake.{v} {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ U : ℕ in atTop,
      ∃ T : Finset ℕ, T ⊆ fullWindow ε U ∧
        (49/100:ℝ) * (fullWindow ε U).card < (T.card:ℝ) ∧
        (∀ d ∈ T, d.Prime ∧ U < d ∧ (d:ℝ) ≤ (U:ℝ)^(2+ε) ∧ d % 18480 = 9239) ∧
        ∀ (D : Type v) [Fintype D] [DecidableEq D] (F : Finset ℕ),
          (F.card:ℝ) ≤ (49/100) * (fullWindow ε U).card →
        ∀ (p₀ : Pick r) (ρ : Matrix (L × D) (L × D) ℂ), ρ.PosSemidef → ρ.trace = 1 →
        ∃ a : PairLaws D,
          (∀ b i j, legal (T \ F) (witnessCount ε U - F.card) (a b i j)) ∧
          let C := raw (T \ F) a r p₀ ∅
          let Y := C * Cᴴ
          Y = encodeJoint thin ∅ ρ ∧ Y.PosSemidef ∧ Y.trace = 1 ∧
          ∀ M : Finset H, Separates M → ∀ b : Bool,
            Identifies b M (683/2048) (receive b M (683/2048) Y) ρ ∧
            ∀ c : ℝ, 0 < c → c ≤ 1 →
              (b = true → M.card ≤ 21 ∨ Regular M c) →
                Identifies b M c (receive b M c Y) ρ := by
  filter_upwards [(AegisOmega.Transfer.prime_snowflake.{v} he).2.2.2] with r hr
  filter_upwards [hr] with U hU
  obtain ⟨T,ht,hr',hp,hw⟩ := hU
  exact ⟨T,ht,hr',hp,fun D _ _ => simultaneous (hw D)⟩

/-- Joint support and the universal scope of the single-profile test. The
22-erasure counterexample here concerns a homogeneous pooling operation. -/
theorem profile_iff :
    (∀ S : Finset H, S.card ≤ 23 → ∀ f g, Word f → Word g →
      (∀ s ∉ S, f s = 0) → (∀ s ∉ S, g s = 0) →
      ∀ s t, f s * g t = f t * g s) ∧
    (∀ M : Finset H, M.card ≤ 21 → Separates M → ∀ T, Homogeneous T →
      (Detects M T ↔ Sees M T)) ∧
    (∀ M : Finset H,
      ((∀ T, Homogeneous T → (Detects M T ↔ Sees M T)) ↔ Detects M (pool M)) ∧
      (Detects M (pool M) ↔ Separates M ∧ UniquePivot M)) ∧
    ∃ M : Finset H, M.card = 22 ∧ Separates M ∧ ¬UniquePivot M ∧
      Homogeneous (pool M) ∧ Sees M (pool M) ∧ ¬Detects M (pool M) := by
  exact ⟨fun _ h _ _ => proportional23 h,
    fun _ hc hs _ => AegisOmega.Transfer.profile_iff hc hs,profile_all,twentyTwo,boundary22⟩

/-- Counts of masks defined by loss of scalar injectivity, and the first
size at which the four-frequency description is incomplete. -/
theorem erasure_spectrum :
    (∀ M : Finset H, M.card ≤ 15 → Separates M) ∧
    (∀ z : H → ℂ, Word z → (∃ s, z s ≠ 0) →
      (Stars.loc z).card ≤ 19 → (Stars.loc z).card = 16) ∧
    (∀ M : Finset H, M.card ≤ 19 → (¬ Separates M ↔ FourLost M)) ∧
    (∀ k : ℕ, k ≤ 3 → (failures (16+k)).card = 284 * Nat.choose 48 k) ∧
    (failures 18).card = 320352 ∧ (failures 19).card = 4912064 ∧
    ∃ M : Finset H, M.card = 20 ∧ ¬Separates M ∧ ¬FourLost M ∧
      ∀ S : Finset H, S ⊂ M → Separates S := by
  exact ⟨fun _ => small_separates,fun _ => support_gap,fun _ => four19,fun _ => failure_count,
    new_counts.1,new_counts.2,twenty,minimal20⟩

/-- A single binary rational works for every separating mask. Exceptions for
the second lift concern the linear response on arbitrary complex inputs.
The physical obstruction below uses genuine states of trace one. -/
theorem universal_contrast.{v} :
    (∀ (M : Finset H) (b : Bool), Collision thin b M (683/2048) ↔ ¬Separates M) ∧
    (∀ (M : Finset H), M.card ≤ 21 → ∀ (b : Bool) (c : ℝ), 0 < c → c ≤ 1 →
      (Collision thin b M c ↔ ¬Separates M)) ∧
    (∀ M : Finset H, Separates M →
      (∃ E : Finset ℝ, E.card ≤ 42 ∧ (∀ c, c ∈ E ↔ 0 < c ∧ c ≤ 1 ∧ ¬Regular M c) ∧
        (M.card ≤ 21 → E = ∅) ∧ (683/2048:ℝ) ∉ E ∧ (∀ c ∈ E, IsAlgebraic ℤ c)) ∧
      (∀ (a b d : ℕ) (c : ℝ), (b:ℝ) * c = a → c ≠ 0 →
        (d:ℤ) ∣ (a:ℤ)-b → Nat.Coprime d b → Nat.Coprime d 2 →
        Squarefree d → 1309 < d → Regular M c) ∧
      ∀ (b : Bool) (D : Type v) [Fintype D] [DecidableEq D]
        (ρ : Matrix (L × D) (L × D) ℂ), ρ.PosSemidef → ρ.trace = 1 →
        Identifies b M (683/2048) (reading b M ρ (683/2048)) ρ) ∧
    ∃ M : Finset H, M.card = 44 ∧ Separates M ∧ Collision thin true M (1/3) ∧
      (∀ c : ℝ, 0 < c → ¬Collision thin false M c) ∧ ¬Collision thin true M 1 ∧
      ∃ (ρ σ : Matrix (L × Unit) (L × Unit) ℂ) (δ : ℝ),
        ρ.PosSemidef ∧ σ.PosSemidef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧
        reading true M ρ (1/3) = reading true M σ (1/3) ∧
        0 < δ ∧ (∀ i j, ‖reading true M ρ (683/2048) i j -
          reading true M σ (683/2048) i j‖ ≤ δ) ∧
        137182 * δ < ‖ρ (5,()) (15,()) - σ (5,()) (15,())‖ := by
  obtain ⟨hc,hs,ht,hn,ho⟩ := Resonance.physical_failure
  refine ⟨decisive,fun _ h b c => collision_iff h b (c:=c),?_,
    Resonance.lost,hc,hs,ht,hn,ho,Resonance.witness⟩
  intro M hm
  refine ⟨finite_exceptions hm,?_,fun b _ _ _ _ => uniform_recovery _ hm b⟩
  intro a b d c he h0 hd hb h2 hsq hbig
  exact (Response.exact_rank _ _).mp (Response.safe hm he h0 hd hb h2 hsq hbig)

/-- A contrast-independent pair, deterministic tests with several contrasts,
and a reference-independent linear decoder for unnormalized readings. -/
theorem calibration.{v} :
    (∀ M : Finset H, PersistentPair M ↔ ¬ Separates M) ∧
    (∀ (M : Finset H) (S : Finset ℝ), (∀ c ∈ S, 0 < c ∧ c ≤ 1) →
      (4 ≤ S.card → (RawTest M S ↔ Separates M)) ∧
      (8 ≤ S.card → (ConditionalTest M S ↔ Separates M))) ∧
    (∀ M : Finset H, Separates M → ∀ (D : Type v) [Fintype D] [DecidableEq D]
        (ρ σ : Matrix (L × D) (L × D) ℂ), ρ.PosSemidef → ρ.trace = 1 →
        σ.PosSemidef → σ.trace = 1 → ∀ S : Finset ℝ, 8 ≤ S.card →
        (∀ c ∈ S, 0 < c ∧ c ≤ 1) →
        (∀ c ∈ S, normalized (reading true M ρ c) = normalized (reading true M σ c)) → ρ = σ) ∧
    ∀ (M : Finset H) (c : ℝ), Regular M c →
      ∃ B : Matrix (L × L) (H × H) ℂ,
        ∀ (D : Type v) [Fintype D] [DecidableEq D] (ρ : Matrix (L × D) (L × D) ℂ)
          (i j : D) (z : H × H → ℂ) (δ : ℝ),
          (∀ p, ‖z p - reading true M ρ c (p.1,i) (p.2,j)‖ ≤ δ) →
          ∀ x, ‖(B *ᵥ z) x - ρ (x.1,i) (x.2,j)‖ ≤ (∑ p, ‖B x p‖) * δ := by
  refine ⟨persistent_iff,fun M S h => ⟨fun hs => raw_iff M hs (fun c hc => (h c hc).1),
    fun hs => normalized_iff M hs h⟩,?_,?_⟩
  · intro M hm D _ _ ρ σ hp ht hq hu S hs
    exact normalized_eight hm hp ht hq hu hs
  · intro M c hr
    exact ⟨Response.decoder M c,fun _ _ _ ρ i j z _ => Response.perturbation hr ρ i j z⟩

/-- An exact replacement for the block test. One family of normalized
profiles works simultaneously for every diagonal mixer, and specializes
to the 361-column response of the second channel at each nonzero contrast. -/
theorem joint_profiles (M : Finset H) (hm : Separates M) :
    ∃ (P : Finset H) (w : H → H → ℂ), ProfileFrame M P w ∧ P.card ≤ 19 ∧
      (∀ T, Detects M T ↔ Resolves M P w T) ∧
      ∀ c : ℝ, c ≠ 0 → (Regular M c ↔ Resolves M P w (walk c 6)) := by
  exact Profiles.simultaneous_profiles M hm

end AegisSubmission

