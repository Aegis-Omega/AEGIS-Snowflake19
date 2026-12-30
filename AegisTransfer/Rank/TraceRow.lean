/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.Trace

/-! Simultaneous tests for three operational versions of state recovery. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.PhysicalCriterion
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Profiles
variable {M P : Finset H} {w : H → H → ℂ} {c : ℝ}

/-- One additional row of coefficients, namely the squared column norms. -/
def traced (M P : Finset H) (w : H → H → ℂ) (T : Mixer) :=
  ∀ a : H → ℂ,
    (∀ u ∉ M, T (fun t => ∑ i ∈ P, a i * w i t * star (w i t)) u = 0) →
    (∑ i ∈ P, a i * (∑ t, w i t * star (w i t))) = 0 →
    ∀ i ∈ P, a i = 0

theorem row_eq (P : Finset H) (w : H → H → ℂ) (a : H → ℂ) :
    ∑ t, Profiles.assemble P w a t t = ∑ i ∈ P, a i * (∑ t, w i t * star (w i t)) := by
  simp only [Profiles.assemble,mul_assoc,Finset.mul_sum]
  rw [sum_comm]

theorem snapshot_zero {X : Single} (h : snapshot X = 0) : X = 0 := by
  have he : encodeJoint thin ∅ X = encodeJoint thin ∅ (0 : Single) := by
    ext ⟨s,⟨⟩⟩ ⟨t,⟨⟩⟩ : 1
    have hh : encodeJoint thin ∅ X (s,()) (t,()) = 0 := congrFun (congrFun h s) t
    rw [hh]
    simp [encodeJoint,liftOp]
  have hr := congrArg (rebuildJoint ∅ (by simp)) he
  exact (joint_recovery (M := ∅) (by simp) X).symm.trans
    (hr.trans (joint_recovery (M := ∅) (by simp) (0 : Single)))

theorem raw_profile (hm : Separates M) (hf : ProfileFrame M P w) (hc : c ≠ 0) :
    (¬Collision thin true M c) ↔ traced M P w (walk c 6) := by
  rw [raw_iff]
  constructor
  · intro ht a hT hs i hi
    have hq : Quiet M (Profiles.assemble P w a) := by
      intro s hs' t ht' hn
      rw [on_rectangle hf a hs' ht',ite_eq_right (fun e => hn e.1)]
    obtain ⟨X,hX⟩ := realizes (is_block hf a)
    have he : snapshot X = Profiles.assemble P w a := funext fun s => funext (hX s)
    have h0 := ht X (by rw [← mass_snapshot,he,row_eq,hs])
      ((visible_zero M hc X).mpr (by rw [he];exact ⟨hq,hT⟩))
    have hv := (hf.2 i hi).1.1
    have hentry := hX i i
    rw [on_rectangle hf a hv hv,ite_eq_left ⟨rfl,hi⟩,h0] at hentry
    simpa [encodeJoint,liftOp] using hentry.symm
  · intro h X ht hx
    obtain ⟨hq,hT⟩ := (visible_zero M hc X).mp hx
    let a := fun i => snapshot X i i
    have he : snapshot X = Profiles.assemble P w a := decomposition hm hf (source_block X () ()) hq
    have hz : ∀ i ∈ P, a i = 0 := by
      apply h
      · change ∀ u ∉ M, walk c 6 (fun t => Profiles.assemble P w a t t) u = 0
        rw [← he]
        exact hT
      · rw [← row_eq,← he,mass_snapshot,ht]
    apply snapshot_zero
    rw [he]
    funext s t
    exact sum_eq_zero fun i hi => by rw [hz i hi,zero_mul,zero_mul]

/-- Same frame and same contrast in all three experiments. -/
theorem three_experiments (M : Finset H) (hm : Separates M) :
    ∃ (P : Finset H) (w : H → H → ℂ), ProfileFrame M P w ∧ P.card ≤ 19 ∧
      ∀ c : ℝ, 0 < c → c ≤ 1 →
        (conditioned M c ↔ Resolves M P w (walk c 6)) ∧
        (rawBit M c ↔ Resolves M P w (walk c 6)) ∧
        ((¬Collision thin true M c) ↔ traced M P w (walk c 6)) := by
  obtain ⟨P,w,hf,hp,hr⟩ := physical_profiles M hm
  exact ⟨P,w,hf,hp,fun d hd h1 =>
    ⟨(hr d hd h1).1,(hr d hd h1).2.1,raw_profile hm hf hd.ne'⟩⟩

end AegisOmega.Transfer.PhysicalCriterion
