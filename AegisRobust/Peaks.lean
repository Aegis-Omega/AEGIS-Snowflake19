/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Corners

/-! Concentration, slicing and direction counts. -/

@[expose] public section

/- AegisSievePeakWallisV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open scoped Classical Topology
set_option maxHeartbeats 1600000

lemma wallis_layer (n : ℕ) :
    (3 * (n:ℝ) + 1) * (n.centralBinom : ℝ)^2 ≤ ((4:ℝ)^n)^2 := by
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    have he : ((n:ℝ)+1) * ((n+1).centralBinom:ℝ) =
        2 * (2*(n:ℝ)+1) * (n.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have h : (3*((n:ℝ)+1)+1) * (2*(2*(n:ℝ)+1))^2 ≤
        16*((n:ℝ)+1)^2*(3*(n:ℝ)+1) := by
      linarith only [Nat.cast_nonneg (α:=ℝ) n]
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1)^2 by positivity)
    calc
      _ = (3*((n:ℝ)+1)+1) * (((n:ℝ)+1)*((n+1).centralBinom:ℝ))^2 := by ring
      _ = (3*((n:ℝ)+1)+1) * (2*(2*(n:ℝ)+1))^2 * (n.centralBinom:ℝ)^2 := by
        rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc (16*((n:ℝ)+1)^2),pow_succ (4:ℝ) n]
        linarith only [mul_le_mul_of_nonneg_left ih (show 0 ≤ 16*((n:ℝ)+1)^2 by positivity)]

lemma middle_layer (n : ℕ) :
    3 * (n:ℝ) * (n.choose (n/2):ℝ)^2 ≤ 2 * ((2:ℝ)^n)^2 := by
  obtain ⟨k,hk⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2,by omega⟩
  rcases hk with rfl|rfl
  · rw [show 2*k/2=k by omega,←Nat.centralBinom_eq_two_mul_choose, pow_mul]
    push_cast
    norm_num
    linarith only [wallis_layer k,sq_nonneg (k.centralBinom:ℝ)]
  · have he : (k+1).centralBinom = 2 * (2*k+1).choose k := by
      rw [show 2*k+1=k+1+k by omega,Nat.centralBinom_eq_two_mul_choose,two_mul,←add_assoc,
        Nat.choose_succ_succ' (k+1+k) k,Nat.choose_symm_add,←two_mul]
    rw [show (2*k+1)/2=k by omega, pow_succ (2:ℝ) (2*k), pow_mul]
    have hw := wallis_layer (k+1)
    rw [he,pow_succ (4:ℝ) k] at hw
    push_cast at *
    norm_num
    linarith only [hw,sq_nonneg ((2*k+1).choose k:ℝ)]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePeakLayerV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open scoped Classical Topology
set_option maxHeartbeats 1600000
variable {P J : Finset ℕ} {h t u : ℝ} {w : ℕ → ℝ}

lemma sperner_on {F : Finset (Finset ℕ)} (hsub : F ⊆ P.powerset)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset ℕ))) :
    F.card ≤ P.card.choose (P.card/2) := by
  let sub := fun A : Finset ℕ => A.subtype (· ∈ P)
  let inc := Function.Embedding.subtype (· ∈ P)
  have back (A : Finset ℕ) (hA : A ∈ F) : (sub A).map inc = A :=
    subtype_map_of_mem (fun _ ha => mem_powerset.mp (hsub hA) ha)
  have inj : Set.InjOn sub (F : Set (Finset ℕ)) := by
    intro A hA B hB h
    exact (back A hA).symm.trans ((congrArg (Finset.map inc) h).trans (back B hB))
  have hc : IsAntichain (· ⊆ ·) ((F.image sub) : Set (Finset ↥P)) := by
    intro U hU V hV hne hu
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hU
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hV
    apply ha hA hB (fun e => hne (congrArg sub e))
    rw [←back A hA,←back B hB]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨y,hu hy,rfl⟩
  have ht := hc.sperner
  rwa [card_image_of_injOn inj,Fintype.card_coe] at ht

def cubePoint (P : Finset ℕ) (w : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  2 * ∑ i ∈ A, w i - ∑ i ∈ P, w i

theorem narrow_layer (hpos : 0 < h) (hw : ∀ p ∈ P, h ≤ w p) (u : ℝ) :
    (P.powerset.filter fun A => u < cubePoint P w A ∧ cubePoint P w A ≤ u + 2*h).card
      ≤ P.card.choose (P.card/2) := by
  apply sperner_on (filter_subset _ _)
  intro A hA B hB hne hab
  obtain ⟨_,hlo,_⟩ := mem_filter.mp hA
  obtain ⟨hb,_,hhi⟩ := mem_filter.mp hB
  obtain ⟨p,hp,hn⟩ := exists_of_ssubset (show A ⊂ B from ⟨hab,fun h => hne (Subset.antisymm hab h)⟩)
  have hs : h ≤ ∑ i ∈ B \ A, w i := (hw p (mem_powerset.mp hb hp)).trans
    (single_le_sum (f:=w) (fun i hi => hpos.le.trans
      (hw i (mem_powerset.mp hb (mem_sdiff.mp hi).1))) (mem_sdiff.mpr ⟨hp,hn⟩))
  unfold cubePoint at hlo hhi
  linarith only [sum_sdiff (f:=w) hab,hs,hlo,hhi]

theorem layers (hpos : 0 < h) (hw : ∀ p ∈ P, h ≤ w p) (u : ℝ) (k : ℕ) :
    (P.powerset.filter fun A => u < cubePoint P w A ∧ cubePoint P w A ≤ u + 2*h*k).card
      ≤ k * P.card.choose (P.card/2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let z := u + 2*h*k
    let R (v v' : ℝ) := P.powerset.filter fun A => v < cubePoint P w A ∧ cubePoint P w A ≤ v'
    have hs : R u (u+2*h*(↑(k+1:ℕ):ℝ)) ⊆ R u z ∪ R z (z+2*h) := by
      intro A hA
      obtain ⟨ha,lo,hi⟩ := mem_filter.mp hA
      rcases le_or_gt (cubePoint P w A) z with hh|hh
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,lo,hh⟩)
      · rw [Nat.cast_succ] at hi
        exact mem_union_right _ (mem_filter.mpr ⟨ha,hh,by unfold z; linarith⟩)
    rw [Nat.succ_mul]
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ih (narrow_layer hpos hw z)))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePeakLawV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open scoped Classical Topology
set_option maxHeartbeats 360000
variable {P J : Finset ℕ} {v t A : ℝ} {w : ℕ → ℝ} {f : ℝ → ℝ}

def cubeMean (P : Finset ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ a ∈ P.powerset, f (cubePoint P w a)) / (2:ℝ)^P.card

lemma cube_insert (P : Finset ℕ) (p : ℕ) (hp : p ∉ P) (w : ℕ → ℝ) (f : ℝ → ℝ) :
    cubeMean (insert p P) w f =
      (cubeMean P w (fun x => f (w p+x)) + cubeMean P w (fun x => f (-w p+x))) / 2 := by
  unfold cubeMean
  rw [sum_powerset_insert hp,card_insert_of_notMem hp,pow_succ]
  have he : (∑ a ∈ P.powerset, f (cubePoint (insert p P) w (insert p a))) =
      ∑ a ∈ P.powerset, f (w p+cubePoint P w a) := by
    refine sum_congr rfl fun a ha => congrArg f ?_
    rw [cubePoint,cubePoint,sum_insert hp,sum_insert (notMem_of_mem_powerset_of_notMem ha hp)]
    ring
  have hn : (∑ a ∈ P.powerset, f (cubePoint (insert p P) w a)) =
      ∑ a ∈ P.powerset, f (-w p+cubePoint P w a) := by
    refine sum_congr rfl fun a _ => congrArg f ?_
    rw [cubePoint,cubePoint,sum_insert hp]
    ring
  rw [he,hn,←add_div,div_div,add_comm]

theorem cube_law (P : Finset ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) :
    RadialLaw P w f (cubeMean P w f) := by
  induction P using Finset.induction_on generalizing f with
  | empty =>
    rw [show cubeMean ∅ w f = f 0 by simp [cubeMean,cubePoint]]
    exact radial_empty w f
  | @insert p P hp ih =>
    rw [cube_insert P p hp]
    exact radial_insert (f:=f) (w:=w) hp (ih (fun x => f (w p+x))) (ih (fun x => f (-w p+x)))

lemma keep_offsets (hj : J ⊆ P)
    (h : ∀ z : ℝ, cubeMean J w (fun x => f (z+x)) ≤ A) :
    ∀ z : ℝ, cubeMean P w (fun x => f (z+x)) ≤ A := by
  have aux (I : Finset ℕ) (hi : Disjoint I J) :
      ∀ z : ℝ, cubeMean (I ∪ J) w (fun x => f (z+x)) ≤ A := by
    induction I using Finset.induction_on with
    | empty => rwa [empty_union]
    | @insert p I hp ih =>
      obtain ⟨hn,hs⟩ := disjoint_insert_left.mp hi
      intro z
      rw [insert_union,cube_insert _ _ (by simp [hp,hn])]
      have h₁ := ih hs (z+w p)
      have h₂ := ih hs (z+ -w p)
      simp only [add_assoc] at h₁ h₂
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        ((add_le_add h₁ h₂).trans_eq (by ring))
  simpa only [sdiff_union_of_subset hj] using aux (P \ J) sdiff_disjoint

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePeakBandV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open scoped Classical Topology
set_option maxHeartbeats 1600000
variable {P J : Finset ℕ} {h t A : ℝ} {w : ℕ → ℝ}

def smallBall (t x : ℝ) : ℝ := if |x| < t then 1 else 0

lemma cube_band (hh : 0 < h) (hw : ∀ p ∈ J, h ≤ w p) (ht : 0 < t) (z : ℝ) :
    (∑ a ∈ J.powerset, smallBall t (z + cubePoint J w a)) ≤
      (t/h+1) * (J.card.choose (J.card/2):ℝ) := by
  let k := ⌈t/h⌉₊
  have hk : t ≤ k*h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hu : (k:ℝ) ≤ t/h+1 := (Nat.ceil_lt_add_one (div_nonneg ht.le hh.le)).le
  let F := J.powerset.filter fun a => |z+cubePoint J w a| < t
  have hs : F ⊆ J.powerset.filter fun a => -t-z < cubePoint J w a ∧
      cubePoint J w a ≤ -t-z+2*h*k := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
    exact mem_filter.mpr ⟨ha,by linarith,by linarith⟩
  have hF := (card_le_card hs).trans (layers hh hw (-t-z) k)
  unfold smallBall
  rw [sum_boole]
  exact le_trans (Nat.cast_le.mpr hF) (by rw [Nat.cast_mul]; gcongr)

theorem offset_band (hh : 0 < h) (hw : ∀ p ∈ J, h ≤ w p) (ht : 0 < t) (z : ℝ) :
    h * Real.sqrt (3*J.card/2) * cubeMean J w (fun x => smallBall t (z+x)) ≤ t+h := by
  have hl : Real.sqrt (3*J.card/2) * J.card.choose (J.card/2) ≤ (2:ℝ)^J.card := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [middle_layer J.card]
  rw [cubeMean,←mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (cube_band hh hw ht z) (by positivity :
      0 ≤ h * Real.sqrt (3*J.card/2))
    _ = (t+h) * (Real.sqrt (3*J.card/2) * J.card.choose (J.card/2)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem small_ball (hj : J ⊆ P) (hh : 0 < h) (hw : ∀ p ∈ J, h ≤ w p)
    (ht : 0 < t) (hJ : 0 < J.card)
    (ha : t+h ≤ A * (h * Real.sqrt (3*J.card/2))) :
    cubeMean P w (smallBall t) ≤ A := by
  have he := keep_offsets (w:=w) (f:=smallBall t) (A:=A) hj (fun z =>
    le_of_mul_le_mul_left ((offset_band hh hw ht z).trans (by rw [mul_comm A] at ha; exact ha))
      (by positivity))
  simpa only [zero_add] using he 0

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePeakShareV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open scoped Classical Topology
set_option maxHeartbeats 1600000
variable {P J : Finset ℕ} {h t A ε c : ℝ} {w : ℕ → ℝ}

def highBall (t x : ℝ) : ℝ := if t ≤ x then 1 else 0

theorem share_pair (hP : towerFree P) (ht : 0 < t) :
    ∃ L, 2*L + cubeMean P w (smallBall t) = 1 ∧
      RadialLaw P w (highBall t) L ∧ RadialLaw P w (fun x => highBall t (-x)) L := by
  obtain ⟨L,hl,hr⟩ := radial_pair P w (highBall t)
  refine ⟨L,?_,hl,hr⟩
  have h₁ := hl towerClass_unit towerClass_fixed hP
  have h₂ := hr towerClass_unit towerClass_fixed hP
  have h₃ := cube_law P w (smallBall t) towerClass_unit towerClass_fixed hP
  have htot (x : ℝ) : highBall t x + highBall t (-x) + smallBall t x = 1 := by
    by_cases hx : |x| < t
    · obtain ⟨h,h'⟩ := abs_lt.mp hx
      have hn : ¬ t ≤ -x := by linarith
      simp [smallBall,highBall,hx,h'.not_ge,hn]
    · rcases le_abs.mp (le_of_not_gt hx) with h|h
      · have hn : ¬ t ≤ -x := by linarith
        simp [smallBall,highBall,hx,h,hn]
      · have hn : ¬ t ≤ x := by linarith
        simp [smallBall,highBall,hx,h,hn]
  have hlim := tendsto_nhds_unique (((h₁.add h₂).add h₃).congr
    (f₂:=thetaAvg towerClass (fun _ => 1)) (fun X => by
      simp only [thetaAvg,←add_div,←sum_add_distrib,←mul_add,htot])) (theta_pnt towerClass_unit)
  have hh : 0 < ((Nat.totient 18480:ℝ)⁻¹) :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by decide)))
  apply mul_right_cancel₀ hh.ne'
  linarith only [hlim]

theorem signed_band_share (he : 0 < ε) (hP : towerFree P) (hj : J ⊆ P)
    (hh : 0 < h) (hw : ∀ p ∈ J, h ≤ w p) (ht : 0 < t) (hJ : 0 < J.card)
    (ha : t+h ≤ A * (h * Real.sqrt (3*J.card/2))) (hc : 0 < c) (hc' : 2*c+A < 1) :
    ∀ᶠ U : ℕ in atTop, ∀ b : ℝ, |b| = 1 → c * (fullWindow ε U).card <
      (((fullWindow ε U).filter fun d => t ≤ b * signSum P w d).card:ℝ) := by
  obtain ⟨L,hl,h₁,h₂⟩ := share_pair (w:=w) hP ht
  have hb := small_ball hj hh hw ht hJ ha
  have hcl : c < L := by linarith only [hl,hb,hc']
  have h₃ := theta_share (G:=fun d => t ≤ signSum P w d) he
    (h₁ towerClass_unit towerClass_fixed hP) hc hcl
  have h₄ := theta_share (G:=fun d => t ≤ -signSum P w d) he
    (h₂ towerClass_unit towerClass_fixed hP) hc hcl
  filter_upwards [h₃,h₄] with U hlo hhi
  intro b hb
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with rfl|rfl
  · simpa only [one_mul] using hlo
  · simpa only [neg_one_mul] using hhi

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePeakPrimesV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 1600000
variable {v A : ℝ}

lemma mass_ceiling {q X : ℕ} [NeZero q] (a : ZMod q) {J : Finset ℕ}
    (h : J ⊆ progress a 0 X) : massP J ≤ J.card * Real.log X := by
  unfold massP
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun p hp =>
    Real.log_le_log (Nat.cast_pos.mpr (mem_filter.mp (h hp)).2.1.pos)
      (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp (h hp)).1).2)

lemma log_subscale (q : ℕ) [NeZero q] (hA : 0 < A) :
    ∀ᶠ X : ℕ in atTop, Real.log X ≤ A * meshScale q X := by
  have hb := Nat.totient_pos.mpr (NeZero.pos q)
  have hh := log_narrow (show (0:ℝ) < 1 by norm_num)
    (show 0 < A^2 * (q.totient:ℝ)⁻¹ by positivity)
  filter_upwards [hh] with X hx
  rw [sub_self,Real.rpow_zero,one_mul] at hx
  apply le_of_sq_le_sq _ (by unfold meshScale; positivity)
  rw [mul_pow,meshScale,Real.sq_sqrt (by have := Real.log_natCast_nonneg X; positivity)]
  linarith only [mul_le_mul_of_nonneg_right hx (Real.log_natCast_nonneg X)]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePeakFractionV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open scoped Classical Topology
set_option maxHeartbeats 1600000
variable {c t s K v ε : ℝ}

lemma lifted_height (q : ℕ) [NeZero q] {X : ℕ} {J : Finset ℕ}
    (hv : 0 < v) (he : K^2 < 3*v^3/2)
    (hJ : v*(q.totient:ℝ)⁻¹*X ≤ J.card * Real.log X) :
    K * meshScale q X ≤ v * Real.log X * Real.sqrt (3*J.card/2) := by
  have hl := Real.log_natCast_nonneg X
  have ht := Nat.totient_pos.mpr (NeZero.pos q)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,meshScale,Real.sq_sqrt (by positivity),mul_pow,mul_pow,
    Real.sq_sqrt (by positivity)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right he.le (show 0 ≤ (q.totient:ℝ)⁻¹*X*Real.log X by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hJ (show 0 ≤ 3*v^2*Real.log X by positivity)]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePeakWindowV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open scoped Classical Topology
set_option maxHeartbeats 1600000
variable {U d Q q X Y N : ℕ} {ε δ β γ b t v c K B V H σ R W L C Z a : ℝ} {S : Finset ℕ}

structure NearPeak (d q X Y N : ℕ) [Fact d.Prime] [NeZero q] (e : ℝ) : Prop where
  discrete : ∀ n : ℕ, X ≤ n → n ≤ Y → |volMove d q n - cornerLinear q X N d| ≤ e
  continuous : ∀ x : ℝ, (X:ℝ) ≤ x → x ≤ Y+1 → |realMove d q x - cornerLinear q X N d| ≤ e

theorem peak_error (hk : PowerCap K) (d q : ℕ) [Fact d.Prime] [NeZero q]
    (hx : 18480 ≤ X) (hy : X ≤ Y) (hY : Y ≤ N) (hU : N ≤ U)
    (hz : spanSize X Y ≤ X) (hs : σ ≤ 1) (hH : 0 ≤ H)
    (hl : AtLevel q (box σ H) β γ U d B V) :
    NearPeak d q X Y N (earlyPrice K*Real.sqrt X + 2*B + 2*X*(B/(U:ℝ)^γ) +
      spanBill K q U X Y d + X*ribbon K q U d N) := by
  have hu : 2 ≤ U := by omega
  have h₁ : 1 ≤ X := by omega
  have hf : |signedLevel d q U| ≤ B/(U:ℝ)^γ := by
    rw [le_div_iff₀ (by have : 0 < U := (by omega); positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by
      have : 0 < U := by omega
      positivity : 0 ≤ (U:ℝ)^γ)).trans (hl.sharp 1 (one_in_box hs hH))
  have hv : motion d q X Y ≤ (X:ℝ) * (B/(U:ℝ)^γ) + spanBill K q U X Y d := by
    unfold motion
    refine (sum_le_sum (fun k hh => level_price d q hk hu
      ((mem_Icc.mp hh).2.trans (hY.trans hU)))).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,spanBill]
    exact add_le_add (mul_le_mul hz hf (abs_nonneg _) (Nat.cast_nonneg X)) le_rfl
  have ha := mul_le_mul_of_nonneg_left (level_price d q hk hu hU) (Nat.cast_nonneg X)
  have hc := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg X)
  have he := real_to_corner hk d q hx (hy.trans hY)
  have hb := hl.centre
  constructor
  · intro n hlo hhi
    refine (abs_sub_le _ (realMove d q X) _).trans ?_
    linarith only [he,hv,hc,ha,hb,motion_volume d q h₁ hlo hhi]
  · intro x hlo hhi
    refine (abs_sub_le _ (realMove d q X) _).trans ?_
    linarith only [he,hv,hc,ha,hb,norm_nonneg (Gq d q 1 - baseG q 1),motion_real d q h₁ hy hlo hhi]

structure PeakBudget (K W δ B γ : ℝ) (X Y N U : ℕ) (e : ℝ) : Prop where
  early : earlyPrice K*Real.sqrt X + 2*B + 2*X*(B/(U:ℝ)^γ) ≤ e
  motion : spanSize X Y^2 * (tailFactor K W * clockLog (N+3) / X) / (δ/2) ≤ e^2
  tail : (X:ℝ)^2 * ((tailFactor K W * clockLog (N+3) / N) / (δ/2)) ≤ e^2

theorem dense_peak (hk : PowerCap K) (q : ℕ) [NeZero q]
    (hx : 18480 ≤ X) (hy : X ≤ Y) (hY : Y ≤ N) (hU : N ≤ U)
    (hz : spanSize X Y ≤ X) (hs : σ ≤ 1) (hH : 0 ≤ H) (hW : 0 ≤ W) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : PeakBudget K W δ B γ X Y N U a)
    (hS : RowMean U S W)
    (hl : ∀ d ∈ S, ∀ [Fact d.Prime], AtLevel q (box σ H) β γ U d B V) :
    ∃ E : Finset ℕ, DensePart δ E S ∧ ∀ d ∈ E, ∀ [Fact d.Prime],
      NearPeak d q X Y N (3*a) := by
  obtain ⟨E,hE,he⟩ := hS.trim_intervals hW K q (by omega : 1 ≤ X) hY (by omega) hδ
  refine ⟨E,hE,?_⟩
  intro d hd _
  obtain ⟨h₁,h₂⟩ := he d hd
  have hr : (X:ℝ)*ribbon K q U d N ≤ a := by
    apply le_of_sq_le_sq _ ha
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans hb.tail
  have hm := le_of_sq_le_sq (h₁.trans hb.motion) ha
  have ht := peak_error hk d q hx hy hY hU hz hs hH (hl d (hE.1 hd))
  have h : earlyPrice K*Real.sqrt X + 2*B + 2*X*(B/(U:ℝ)^γ) +
      spanBill K q U X Y d + X*ribbon K q U d N ≤ 3*a := by linarith only [hr,hm,hb.early]
  exact ⟨fun n lo hi => (ht.discrete n lo hi).trans h,
    fun x lo hi => (ht.continuous x lo hi).trans h⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePeakBudgetV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open scoped Classical Topology
set_option maxHeartbeats 1600000
variable {U d Q q X Y N : ℕ} {ε δ β γ b t v c K B V H σ R W L C Z a : ℝ} {S : Finset ℕ}

lemma scaled_width (q : ℕ) [NeZero q] (hk : 0 ≤ K) (hδ : 0 < δ) (hv : 0 < v) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ X : ℕ in atTop, ∀ z : ℝ, 0 ≤ z → z ≤ ρ*X →
        z^2 * (K * clockLog (X^2+3) / X) / (δ/2) ≤ (v*meshScale q X)^2 := by
  let a := (100*v)^2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨ρ,hρ,hρ',hh⟩ := relative_width q hk (mul_pos ha hδ)
  refine ⟨ρ,hρ,hρ',?_⟩
  filter_upwards [hh] with X ht
  intro z hz hz'
  have ht' := mul_le_mul_of_nonneg_left (ht z hz hz') ha.le
  rw [←mul_div_assoc, mul_div_assoc a δ, mul_div_mul_left _ _ ha.ne'] at ht'
  exact ht'.trans_eq (by unfold a;ring)

lemma cutoff_control {ρ : ℝ} (hx : 0 < X) (hN : 0 < N) (hδ : 0 < δ)
    (hk : 0 ≤ K) (hscale : (X:ℝ) ≤ ρ^2*N) :
    (X:ℝ)^2 * ((K/N) / (δ/2)) ≤ (ρ*X)^2 * (K/X) / (δ/2) := by
  rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (half_pos hδ).le
  rw [div_le_div_iff₀
    (show 0 < (N:ℝ) by positivity) (show 0 < (X:ℝ) by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hscale (show 0 ≤ (X:ℝ)^2 * K by positivity)]

lemma small_front (K B : ℝ) (hB : 0 ≤ B) (hv : 0 < v) (q : ℕ) [NeZero q] :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, ∀ γ : ℝ, Real.sqrt X ≤ (U:ℝ)^γ →
      earlyPrice K * Real.sqrt X + 2*B + 2*X*(B/(U:ℝ)^γ) ≤ v*meshScale q X := by
  filter_upwards [mesh_grows q ((earlyPrice K + 4*B) / v),eventually_ge_atTop 1] with X hh hx
  intro U γ h
  have hs := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ X by exact_mod_cast hx)
  have hu : 0 < (U:ℝ)^γ := by linarith
  have ht : 2*X*(B/(U:ℝ)^γ) ≤ 2*B*Real.sqrt X := by
    rw [←mul_div_assoc,div_le_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*B*Real.sqrt X by positivity),
      congrArg (fun z => B*z) (Real.mul_self_sqrt (Nat.cast_nonneg X))]
  rw [div_mul_eq_mul_div,div_le_iff₀ hv] at hh
  linarith only [ht,hh,mul_le_mul_of_nonneg_left hs hB]

theorem peak_budget (q : ℕ) [NeZero q] (hW : 0 ≤ W) (hδ : 0 < δ)
    (hv : 0 < v) (K : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ B : ℝ, 0 ≤ B → ∀ᶠ X : ℕ in atTop,
      ∀ Y N U : ℕ, ∀ γ : ℝ, X ≤ Y → Y ≤ N → N ≤ X^2 →
      spanSize X Y ≤ ρ*X → (X:ℝ) ≤ ρ^2*N → Real.sqrt X ≤ (U:ℝ)^γ →
        PeakBudget K W δ B γ X Y N U (v*meshScale q X) := by
  have ha := tailFactor_pos K hW
  obtain ⟨ρ,hρ,hρ',hh⟩ := scaled_width q ha hδ hv
  refine ⟨ρ,hρ,hρ',?_⟩
  intro B hB
  filter_upwards [hh,small_front K B hB hv q,eventually_ge_atTop 1] with X hr hf hx
  intro Y N U γ hY hN hN' hZ hg hU
  have hmono : tailFactor K W * clockLog (N+3) ≤ tailFactor K W * clockLog (X^2+3) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.add_le_add_right hN' 3)))) ha
  refine ⟨hf U γ hU,?_,?_⟩
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hmono (Nat.cast_nonneg X)) (sq_nonneg _))
      (half_pos hδ).le).trans (hr _ (Nat.cast_nonneg _) hZ)
  · exact (cutoff_control (by omega) (by omega) hδ
      (mul_nonneg ha (clockLog_pos _).le) hg).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hmono (Nat.cast_nonneg X)) (sq_nonneg _))
        (half_pos hδ).le).trans (hr _ (by positivity) le_rfl))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePeakSliceV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 1600000
variable {U d Q q X Y N : ℕ} {ε δ β γ b t v c K B V H σ R W L C Z a A T η : ℝ} {S : Finset ℕ}
variable {k r p : ℕ} {s : ℝ}

lemma short_mass (q : ℕ) [NeZero q] (k X : ℕ) :
    massP (bandP 0 (X/k) q) ≤ Real.log 4 * (↑(X/k:ℕ):ℝ) := by
  let n := X/k
  have hs : bandP 0 n q ⊆ (Ioc 0 ⌊(n:ℝ)⌋₊).filter Nat.Prime := by
    rw [Nat.floor_natCast]
    exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  exact (mass_mono hs).trans (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))

lemma short_mass_small (q : ℕ) [NeZero q] (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ X : ℕ, massP (bandP 0 (X/k) q) ≤ b*X := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (Real.log 4 / b))] with k hk
  intro X
  apply (short_mass q k X).trans
  have h : (k:ℝ) * (↑(X/k:ℕ):ℝ) ≤ X := by exact_mod_cast Nat.mul_div_le X k
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hk)
      (Nat.cast_nonneg (α:=ℝ) (X/k))
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h hb.le]

lemma slice_weight (hk : 0 < k) (hv : v < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, X/k < p → p ≤ X → v * Real.log X ≤ cornerCoeff X p := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop (Real.log k / (1-v))),
    eventually_ge_atTop 1] with X h hX
  intro p hp hx
  rw [cornerCoeff,ite_eq_left hx]
  have ht := (Nat.div_lt_iff_lt_mul hk).mp hp
  have hh := Real.log_le_log (show (0:ℝ) < X by positivity)
    (show (X:ℝ) ≤ (p:ℝ)*k by exact_mod_cast ht.le)
  rw [Real.log_mul (by have := Nat.zero_lt_of_lt hp;positivity) (by positivity)] at hh
  linarith only [hh,(div_le_iff₀ (show 0 < 1-v by linarith)).mp
    (show Real.log k/(1-v) ≤ Real.log X from h)]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePeakWordV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open scoped Classical Topology
set_option maxHeartbeats 510000
variable {U d Q q X Y N : ℕ} {ε δ β γ b t v c K B V H σ R W L C Z a A T η : ℝ} {S : Finset ℕ}
variable {k r p : ℕ} {s : ℝ}

def wordSign (b : Bool) : ℝ := if b then 1 else -1

variable {m : ℕ} {l z : Fin m → ℕ}
end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePeakWordsV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open scoped Classical Topology
set_option maxHeartbeats 510000
variable {U d Q q X Y N : ℕ} {ε δ β γ b t v c K B V H σ R W L C Z a A T η : ℝ} {S : Finset ℕ}
variable {k r p : ℕ} {s : ℝ}

lemma meet_all {ι : Type*} {D J : Finset ℕ} (I : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ I, ∃ E : Finset ℕ, DensePart δ E D ∧ ∀ d ∈ E, P i d) (hJ : J ⊆ D)
    (hcnt : (c+I.card*δ)*D.card < (J.card:ℝ)) :
    ∃ E : Finset ℕ, E ⊆ J ∧ c*D.card < (E.card:ℝ) ∧ ∀ d ∈ E, ∀ i ∈ I, P i d := by
  induction I using Finset.induction_on generalizing J with
  | empty => exact ⟨J,Subset.rfl,by simpa using hcnt,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨E,he,hh⟩ := h i (mem_insert_self _ _)
    have hx := share_meets (c:=c+I.card*δ) hJ
      (by rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hcnt
          linarith only [hcnt]) he
    obtain ⟨F,hf,hc,hs⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
      (Subset.trans inter_subset_right hJ) hx
    refine ⟨F,Subset.trans hf inter_subset_right,hc,?_⟩
    intro d hd j hj
    rcases mem_insert.mp hj with rfl|h'
    · exact hh d (mem_inter.mp (hf hd)).1
    · exact hs d hd j h'

variable {m : ℕ} {l z : Fin m → ℕ}
end AegisOmega.KernelMean.Packet.Dyadic
end
end
