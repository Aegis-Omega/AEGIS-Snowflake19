/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Motion

/-! Quartic cells and signed approximation. -/

@[expose] public section

/- AegisSieveRadialLawV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical Topology
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}

def RadialLaw (P : Finset ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ {M : ℕ} [NeZero M] {a : ZMod M}, IsUnit a → fixedClass a → independentCols M P →
    Tendsto (thetaAvg a (fun d => f (signSum P w d))) atTop (𝓝 (L * (M.totient:ℝ)⁻¹))

lemma radial_empty (w : ℕ → ℝ) (f : ℝ → ℝ) : RadialLaw ∅ w f (f 0) := by
  intro M _ a ha _ _
  refine ((theta_pnt ha).const_mul (f 0)).congr fun X => ?_
  simp only [thetaAvg,signSum,sum_empty,←mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun d _ => by ring

omit [NeZero M] in
lemma theta_exception {v w : ℕ → ℝ} (hp : p.Prime)
    (he : ∀ d : ℕ, d.Prime → d ≠ p → v d = w d)
    (hc : Tendsto (thetaAvg a v) atTop (𝓝 L)) :
    Tendsto (thetaAvg a w) atTop (𝓝 L) := by
  let t := if (p:ZMod M) = a then Real.log p * (w p - v p) else 0
  have ht : Tendsto (fun X : ℕ => t / X) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := hc.add ht
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop p] with X hX
  have hr : (∑ d ∈ progress a 0 X, Real.log d * w d) =
      (∑ d ∈ progress a 0 X, Real.log d * v d) +
        ∑ d ∈ progress a 0 X, if d = p then Real.log d * (w d - v d) else 0 := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    by_cases h : d = p
    · rw [ite_eq_left h]; ring
    · rw [ite_eq_right h,he d (mem_filter.mp hd).2.1 h,add_zero]
  simp only [thetaAvg,hr,sum_ite_eq',add_div]
  simp [progress,hX,hp,hp.pos,t]

theorem radial_insert (hn : p ∉ P)
    (h₁ : RadialLaw P w (fun x => f (w p+x)) L)
    (h₂ : RadialLaw P w (fun x => f (-w p+x)) R) :
    RadialLaw (insert p P) w f ((L+R)/2) := by
  intro M _ a ha h hP
  obtain ⟨hp,ho,hc⟩ := hP p (mem_insert_self _ _)
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : independentCols M P := fun r hr => hP r (mem_insert_of_mem hr)
  let g := fun d => f (w p+signSum P w d)
  let j := fun d => f (-w p+signSum P w d)
  have hz {C : ℝ} (k : ℕ → ℝ) (h' : ∀ b : ZMod p, IsUnit b →
      Tendsto (thetaAvg (refineClass hc a b) k) atTop (𝓝 (C * ((M*p).totient:ℝ)⁻¹))) :=
    theta_cancel h hc hp ho _ h'
  have z₁ := hz (C:=L) g fun b hb =>
    h₁ (refine_unit hc ha hb) (refine_fixed hc h b) (next_cols ht hp hn)
  have z₂ := hz (C:=R) j fun b hb =>
    h₂ (refine_unit hc ha hb) (refine_fixed hc h b) (next_cols ht hp hn)
  have hh := (((h₁ ha h ht).add (h₂ ha h ht)).add (z₁.sub z₂)).div_const 2
  rw [show (L * (M.totient:ℝ)⁻¹ + R * (M.totient:ℝ)⁻¹ + (0 - 0))/2 =
    (L+R)/2 * (M.totient:ℝ)⁻¹ by ring] at hh
  refine theta_exception (v:=fun d => (g d + j d + (symbol d p*g d - symbol d p*j d))/2)
    hp ?_ (hh.congr fun X => ?_)
  · intro d hd hne
    have hs := sq_prime hp hd
    rw [ite_eq_right hne,sub_zero] at hs
    have hor : symbol d p = 1 ∨ symbol d p = -1 := by
      rcases mul_eq_zero.mp (show (symbol d p - 1)*(symbol d p + 1) = 0 by nlinarith) with hh|hh
      · left; linarith
      · right; linarith
    rw [signSum,sum_insert hn]
    change _ = f (w p * symbol d p + signSum P w d)
    rcases hor with hh|hh <;> simp only [hh,mul_one,mul_neg_one,g,j] <;> ring
  · change ((thetaAvg a g X + thetaAvg a j X) +
      (thetaAvg a (fun d => symbol d p*g d) X - thetaAvg a (fun d => symbol d p*j d) X))/2 = _
    simp only [thetaAvg,←add_div,←sub_div,←sum_add_distrib,←sum_sub_distrib]
    rw [div_right_comm,sum_div _ _ 2]
    congr 1
    exact sum_congr rfl fun d _ => by ring

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFourthLawV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

theorem radial_pair (P : Finset ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) :
    ∃ L, RadialLaw P w f L ∧ RadialLaw P w (fun x => f (-x)) L := by
  induction P using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨_,radial_empty w f,by intro M _ a ha hh hP; simpa only [neg_zero] using radial_empty w (fun x => f (-x)) ha hh hP⟩
  | @insert p P hn ih =>
    obtain ⟨L,h₁,h₁'⟩ := ih fun x => f (w p+x)
    obtain ⟨R,h₂,h₂'⟩ := ih fun x => f (-w p+x)
    refine ⟨_,radial_insert (f:=f) hn h₁ h₂,?_⟩
    rw [add_comm L R]
    apply radial_insert hn
    · simp only [neg_add]; exact h₂'
    · simp only [neg_add,neg_neg]; exact h₁'

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveReadingCountV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

def towerClass : ZMod 18480 := ((9239:ℕ):ZMod 18480)

lemma towerClass_unit : IsUnit towerClass :=
  (ZMod.isUnit_iff_coprime _ _).mpr (by decide)

lemma towerClass_fixed : fixedClass towerClass := fun _ _ h => in_class h

lemma tower_progress : fullWindow ε U ⊆ progress towerClass 0 (roof ε U) := by
  intro d hd
  obtain ⟨_,hh,hp,hr⟩ := in_full.mp hd
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,Nat.le_floor hh⟩,
    hp,(ZMod.natCast_eq_natCast_iff' ..).mpr hr⟩

lemma weight_floor (hX : 1 ≤ X) (ht : 0 < t)
    (hP : ∀ d ∈ P, 0 < d) :
    (1-t) * Real.log X * P.card ≤ massP P + (X:ℝ)^(1-t)*Real.log X := by
  let A := (X:ℝ)^(1-t)
  let Y : Finset ℕ := P.filter fun d : ℕ => (d:ℝ) ≤ A
  have hs : Y ⊆ Ioc 0 ⌊A⌋₊ := by
    intro d hd
    obtain ⟨hd,hg⟩ := mem_filter.mp hd
    exact mem_Ioc.mpr ⟨hP d hd,Nat.le_floor hg⟩
  have hA : 0 ≤ A := by unfold A; positivity
  have hh : (Y.card:ℝ) ≤ A := by
    have hh' := card_le_card hs
    rw [Nat.card_Ioc,Nat.sub_zero] at hh'
    exact (Nat.cast_le.mpr hh').trans (Nat.floor_le hA)
  have hr := Real.log_natCast_nonneg X
  calc
    _ ≤ ∑ d ∈ P, (Real.log d + if (d:ℝ) ≤ A then Real.log X else 0) := by
      rw [mul_comm _ (P.card:ℝ),←nsmul_eq_mul,←sum_const]
      apply sum_le_sum
      intro d hd
      split
      · nlinarith [Real.log_natCast_nonneg d]
      · have ha : 0 < A := Real.rpow_pos_of_pos (by positivity) _
        have hz := Real.log_le_log ha (le_of_not_ge ‹¬ (d:ℝ) ≤ A›)
        rw [show A = (X:ℝ)^(1-t) from rfl,Real.log_rpow (by positivity)] at hz
        simpa using hz
    _ = massP P + (Y.card:ℝ)*Real.log X := by
      rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hr)

lemma log_narrow (ht : 0 < t) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^(1-t)*Real.log X ≤ C * X := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop ht).bound hC),eventually_ge_atTop 1] with X h hx
  change ‖Real.log X‖ ≤ C * ‖(X:ℝ)^t‖ at h
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg X),Real.norm_of_nonneg (by positivity)] at h
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ (X:ℝ)^(1-t) by positivity)).trans_eq
  rw [mul_left_comm,←Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveThetaShareV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology
variable {G : ℕ → Prop}

lemma progress_price (g : ℕ → Prop) (ε : ℝ) (U : ℕ) :
    (∑ d ∈ progress towerClass 0 (roof ε U), Real.log d * if g d then 1 else 0) ≤
      Real.log (roof ε U) * (U + ((fullWindow ε U).filter g).card:ℝ) := by
  let X := roof ε U
  let E := (progress towerClass 0 X).filter g
  have hs : E ⊆ Ioc 0 U ∪ (fullWindow ε U).filter g := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
    obtain ⟨hi,hp,hr⟩ := mem_filter.mp h₁
    rcases le_or_gt d U with h|h
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hp.pos,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨in_full.mpr ⟨h,
      (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans (Nat.floor_le (by positivity)),
      hp,in_class hr⟩,h₂⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  simp only [mul_ite,mul_one,mul_zero,←sum_filter]
  apply (sum_le_card_nsmul E (fun d => Real.log d) (Real.log X)
    (fun d hd => Real.log_le_log (Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hd).1).2.1.pos)
      (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2))).trans
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (Real.log_natCast_nonneg _)

lemma theta_deficit (he : 0 < ε) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hc : 0 < C) :
    ∀ᶠ U : ℕ in atTop,
      (1-t)*Real.log (roof ε U)*(fullWindow ε U).card ≤
        (∑ d ∈ progress towerClass 0 (roof ε U), Real.log d * 1) + C*(roof ε U:ℝ) ∧
      Real.log (roof ε U)*U ≤ C*(roof ε U:ℝ) := by
  filter_upwards [(roof_late he).eventually (log_narrow ht hc),eventually_ge_atTop 2]
    with U h hu
  have h₁ : 1 ≤ roof ε U := le_trans (by nlinarith) (roof_sq he (by omega : 1 ≤ U))
  constructor
  · simp only [mul_one]
    exact (weight_floor h₁ ht (fun d hd => (in_full.mp hd).2.2.1.pos)).trans
      (add_le_add (mass_mono tower_progress) h)
  rw [mul_comm]
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  apply le_trans (b:=Real.sqrt (roof ε U))
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast roof_sq he (by omega : 1 ≤ U)
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h₁) (by linarith)

theorem theta_share (he : 0 < ε)
    (hg : Tendsto (thetaAvg towerClass (fun d => if G d then 1 else 0))
      atTop (𝓝 (L * ((18480:ℕ).totient:ℝ)⁻¹)))
    (hc : 0 < c) (hcl : c < L) :
    ∀ᶠ U : ℕ in atTop, c * (fullWindow ε U).card <
      (((fullWindow ε U).filter G).card:ℝ) := by
  let b := ((18480:ℕ).totient:ℝ)⁻¹
  have hb : 0 < b := inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by decide)))
  let t := min (1/2) ((L-c)/(2*L))
  have hL := hc.trans hcl
  have ht : 0 < t := lt_min (by norm_num) (by exact div_pos (by linarith) (by positivity))
  have ht' : t ≤ 1/2 := min_le_left _ _
  have hlt : c < (1-t)*L := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*L)).mp (min_le_right (1/2) ((L-c)/(2*L)))
    change t * (2*L) ≤ L-c at hh
    nlinarith
  obtain ⟨C,hC,hC'⟩ := exists_between (show 0 < ((1-t)*(L*b)-c*b) / (2+c) by
    apply div_pos _ (by positivity)
    rw [←mul_assoc]; exact sub_pos.mpr (mul_lt_mul_of_pos_right hlt hb))
  have hl := (lt_div_iff₀ (by positivity : 0 < 2+c)).mp hC'
  have hlim := (hg.const_mul (1-t)).sub ((theta_pnt towerClass_unit).const_mul c)
  have hl' : C*(2+c) < (1-t)*(L*b)-c*b := hl
  filter_upwards [(roof_late he).eventually (hlim.eventually (lt_mem_nhds hl')),
    theta_deficit he ht ht' hC,(roof_late he).eventually (eventually_ge_atTop 2)]
    with U h hu hU
  let X := roof ε U
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hU)
  have hlog := Real.log_pos hx
  simp only [thetaAvg,←mul_div_assoc,←sub_div] at h
  have ha := (lt_div_iff₀ (zero_lt_one.trans hx)).mp h
  have ht₀ : 0 < 1-t := by linarith
  have hB := mul_le_mul_of_nonneg_left (progress_price G ε U) ht₀.le
  have hz := mul_nonneg ht.le (mul_nonneg hC.le (Nat.cast_nonneg X))
  apply lt_of_mul_lt_mul_left _ (mul_pos ht₀ hlog).le
  unfold X at *
  linarith only [ha,hB,mul_le_mul_of_nonneg_left hu.1 hc.le,
    mul_le_mul_of_nonneg_left hu.2 ht₀.le,hz,mul_pos hC (show 0 < (roof ε U:ℝ) by linarith)]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveCrestShareV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

def towerFree (P : Finset ℕ) := independentCols 18480 P

lemma free_band (hX : 18480 ≤ X) (Y q : ℕ) : towerFree (bandP X Y q) := by
  intro p hp
  obtain ⟨h,ho,_⟩ := band_support hX Y q p hp
  have hh := band_above X Y q p hp
  exact ⟨h,ho,Nat.Coprime.symm (h.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (hX.trans_lt hh)))⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveInteriorMassV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

lemma meshScale_pos [NeZero q] (hX : 1 < X) : 0 < meshScale q X := by
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  have hh := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  unfold meshScale; positivity

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveMeshFractionV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

theorem mesh_grows (q : ℕ) [NeZero q] (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, B * Real.sqrt X ≤ meshScale q X := by
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  have hh : (0:ℝ) < q.totient := by positivity
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (B^2*q.totient))] with X hx
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hz : B^2 ≤ (q.totient:ℝ)⁻¹ * Real.log X := by
    rw [←div_eq_inv_mul,le_div_iff₀ hh];exact hx
  exact (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg X)).trans_eq (by ring)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveCornerSeriesV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

def cornerCoeff (X p : ℕ) : ℝ := if p ≤ X then Real.log p else X * harmΛ p

def cornerLinear (q X N d : ℕ) := signSum (bandP 18480 N q) (cornerCoeff X) d

def signedLevel (d q k : ℕ) [Fact d.Prime] [NeZero q] :=
  (residualG d q k 1).re

theorem real_terminal (d q : ℕ) [Fact d.Prime] [NeZero q] (hX : 1 ≤ X) (N : ℕ) :
    realMove d q X = pref (signedClass d q) X +
      X * (harmonicMass (signedClass d q) N - harmonicMass (signedClass d q) X) -
      X * signedLevel d q N := by
  have hp : pref (lamK d q) X - pref (primeClass q) X = -pref (signedClass d q) X := by
    simp only [signedClass,pref,sum_sub_distrib];ring
  rw [realMove,original_cut,baseRem,signedLevel,residualG,Complex.add_re,
    Complex.sub_re,class_at_one,Complex.ofReal_re]
  linear_combination riesz_cell (lamK d q) hX le_rfl (by linarith : (X:ℝ) ≤ X+1) -
    riesz_cell (primeClass q) hX le_rfl (by linarith : (X:ℝ) ≤ X+1) +
    X * mass_gap d q X - X * gap_harmonic d q X - hp

lemma corner_cut (d q : ℕ) (hx : 18480 ≤ X) (hn : X ≤ N) :
    cornerLinear q X N d = signSum (bandP 18480 X q) (fun p => Real.log p) d +
      X * primeBand (symbol d) q X N := by
  unfold cornerLinear signSum primeBand bandP progress
  simp only [sum_filter]
  rw [←sum_Ioc_consecutive _ hx hn,mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · simp only [cornerCoeff,ite_eq_left (mem_Ioc.mp hi).2]
  · simp only [cornerCoeff,ite_eq_right (not_le.mpr (mem_Ioc.mp hi).1),mul_ite,mul_zero,mul_assoc]

lemma corner_first (hc : PowerCap C) (d q : ℕ) [Fact d.Prime] (hx : 18480 ≤ X) :
    |pref (signedClass d q) X - signSum (bandP 18480 X q) (fun p => Real.log p) d| ≤
      ClassSupply.chev * 18480 + C * Real.sqrt X := by
  have hp := (sum_le_sum (s:=Ioc 0 18480) (fun n _ => ripple_abs (symbol_global d) q n)).trans
    (ClassSupply.mass _)
  have hp' : |∑ i ∈ Ioc 0 18480, signedClass d q i| ≤ ClassSupply.chev * 18480 := by
    rw [ripple_symbol]
    exact (abs_sum_le_sum_abs _ _).trans (by simpa using hp)
  have hh : (∑ i ∈ Ioc 18480 X, if i.Prime then (0:ℝ) else vonMangoldt i) ≤
      C * Real.sqrt X := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc_left (Nat.zero_le 18480)) ?_) (hc.2 _)
    intro i _ _
    split <;> first | exact le_rfl | exact vonMangoldt_nonneg
  rw [pref,←sum_Ioc_consecutive _ (Nat.zero_le 18480) hx,add_sub_assoc]
  apply (abs_add_le _ _).trans
  refine add_le_add hp' ?_
  rw [signSum,bandP,progress,sum_filter,←sum_sub_distrib,ripple_symbol]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hh)
  intro i _
  by_cases hp : i.Prime
  · by_cases hv : (i:ZMod q) = 1 <;>
      simp [hp,hv,ripple,primeClass,vonMangoldt.residueClass,Set.indicator,vonMangoldt_apply_prime hp]
  · simp only [hp,false_and,ite_false,sub_zero]
    exact ripple_abs (symbol_global d) q i

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveCornerCostV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

def earlyPrice (C : ℝ) := ClassSupply.chev * 18480 + 9*C

theorem real_to_corner (hc : PowerCap C) (d q : ℕ) [Fact d.Prime] [NeZero q]
    (hx : 18480 ≤ X) (hn : X ≤ N) :
    |realMove d q X - cornerLinear q X N d| ≤
      earlyPrice C * Real.sqrt X + X * |signedLevel d q N| := by
  have hX : 1 ≤ X := by omega
  have hr := Real.sqrt_pos.mpr (show (0:ℝ) < X by positivity)
  have h₁ := corner_first hc d q hx
  have h₂ : |harmonicMass (signedClass d q) N - harmonicMass (signedClass d q) X -
      primeBand (symbol d) q X N| ≤ 8*C/Real.sqrt X := by
    rw [ripple_symbol]
    exact (remove_powers _ (symbol_global d) q hn).trans (power_rate hc hX N)
  have h₃ : (X:ℝ)*(8*C/Real.sqrt X) = 8*C*Real.sqrt X := by
    rw [←mul_div_assoc,div_eq_iff hr.ne',mul_assoc (8*C),Real.mul_self_sqrt (by positivity),mul_comm]
  have h₄ : ClassSupply.chev * 18480 ≤ ClassSupply.chev * 18480 * Real.sqrt X := by
    apply le_mul_of_one_le_right (by have := chev_pos;positivity)
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hX)
  have h₆ := (abs_le.mp h₂)
  have hf := abs_le.mp h₁
  have ht : |signedLevel d q N| ≤ |signedLevel d q N| := le_rfl
  have h₇ := abs_le.mp ht
  rw [real_terminal d q hX N,corner_cut d q hx hn,earlyPrice,abs_le]
  constructor <;> linarith only [hf.1,hf.2,h₃,h₄,
    mul_le_mul_of_nonneg_left h₆.1 (Nat.cast_nonneg X),
    mul_le_mul_of_nonneg_left h₆.2 (Nat.cast_nonneg X),
    mul_le_mul_of_nonneg_left h₇.1 (Nat.cast_nonneg X),
    mul_le_mul_of_nonneg_left h₇.2 (Nat.cast_nonneg X)]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveCornerMotionV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

def motion (d q X Y : ℕ) [Fact d.Prime] [NeZero q] :=
  ∑ k ∈ Icc X Y, |signedLevel d q k|

lemma crossing_cell (hY : X ≤ Y) (hx : (X:ℝ) ≤ x) (hy : x ≤ (Y:ℝ)+1) :
    ∃ n : ℕ, X ≤ n ∧ n ≤ Y ∧ (n:ℝ) ≤ x ∧ x ≤ (n:ℝ)+1 := by
  rcases le_total x Y with h|h
  · exact ⟨⌊x⌋₊,Nat.le_floor hx,Nat.floor_le_of_le h,
      Nat.floor_le ((Nat.cast_nonneg _).trans hx),(Nat.lt_floor_add_one x).le⟩
  exact ⟨Y,hY,le_rfl,h,hy⟩

theorem motion_real (d q : ℕ) [Fact d.Prime] [NeZero q] (hX : 1 ≤ X) (hY : X ≤ Y)
    (hx : (X:ℝ) ≤ x) (hy : x ≤ (Y:ℝ)+1) :
    |realMove d q x - realMove d q X| ≤ motion d q X Y := by
  obtain ⟨n,hn,hn',hl,hh⟩ := crossing_cell hY hx hy
  have hcut : Icc X Y = (range (Y+1)).filter (fun k => X ≤ k) := by ext;simp;omega
  rw [realMove,realMove,real_slope_identity (hX.trans hn) hn' hl hh,
    real_slope_identity hX hY le_rfl (by linarith : (X:ℝ) ≤ X+1),neg_sub_neg,
    ←sum_sub_distrib,motion,hcut,sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  by_cases h : X ≤ k
  · have hv : lastWeight X X k = 0 := by
      rcases h.eq_or_lt with rfl|ht
      · simp [lastWeight]
      · simp [lastWeight,not_le.mpr ht,ht.ne']
    rw [ite_eq_left h,hv,zero_mul,zero_sub,abs_neg,abs_mul,abs_of_nonneg (lastWeight_ok hl hh k).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (lastWeight_ok hl hh k).2
  · have h₀ : k < X := by omega
    have h₁ := h₀.trans_le hn
    simp [h,lastWeight,h₀.le,h₀.ne,h₁.le,h₁.ne]

theorem motion_volume (d q : ℕ) [Fact d.Prime] [NeZero q]
    (hX : 1 ≤ X) (hn : X ≤ n) (hn' : n ≤ Y) :
    |volMove d q n - realMove d q X| ≤ motion d q X Y + ‖Gq d q 1 - baseG q 1‖ := by
  have hl : (X:ℝ) ≤ n+1 := by linarith [show (X:ℝ) ≤ n by exact_mod_cast hn]
  have hh : (n:ℝ)+1 ≤ Y+1 := by exact_mod_cast Nat.succ_le_succ hn'
  have hz := motion_real d q hX (hn.trans hn') hl hh
  have he : realMove d q ((n:ℝ)+1) = volMove d q n - (Gq d q 1 - baseG q 1).re := by
    unfold realMove volMove
    rw [real_join d q (hX.trans hn) (by linarith : (n:ℝ) ≤ n+1) le_rfl,
      volume_exact,sub_self,zero_mul,sub_zero]
  rw [he] at hz
  have ha := Complex.abs_re_le_norm (Gq d q 1 - baseG q 1)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hz).1,(abs_le.mp ha).1],
    by linarith only [(abs_le.mp hz).2,(abs_le.mp ha).2]⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLateReadingsV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

def spanBill (C : ℝ) (q U X Y d : ℕ) := ∑ k ∈ Icc X Y, ribbon C q U d k

def spanSize (X Y : ℕ) : ℝ := (Icc X Y).card

theorem RowMean.interval_energy (hs : RowMean U S W) (hw : 0 ≤ W) (C : ℝ) (q : ℕ)
    (hx : 1 ≤ X) (hy : Y ≤ N) :
    ∑ d ∈ S, spanBill C q U X Y d ^ 2 ≤
      S.card * (spanSize X Y ^ 2 * (tailFactor C W * clockLog (N+3) / X)) := by
  have hR : 0 ≤ tailFactor C W * clockLog (N+3) :=
    mul_nonneg (tailFactor_pos C hw) (clockLog_pos _).le
  have hk (k : ℕ) (hk : k ∈ Icc X Y) :
      ∑ d ∈ S, ribbon C q U d k ^ 2 ≤ S.card * (tailFactor C W * clockLog (N+3) / X) := by
    obtain ⟨hl,hh⟩ := mem_Icc.mp hk
    rw [←mul_div_assoc]
    refine (hs.ribbon_second hw C q (show k < N+1 by omega)).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg S.card) hR)
      (by positivity) (Nat.cast_le.mpr (hl.trans (le_max_left _ _)))
  unfold spanBill
  refine (sum_le_sum (s:=S) (fun d _ =>
    sq_sum_le_card_mul_sum_sq (s:=Icc X Y) (f:=fun k => ribbon C q U d k))).trans ?_
  rw [←mul_sum,sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hk) (Nat.cast_nonneg _)).trans_eq
  rw [sum_const,nsmul_eq_mul,spanSize]
  ring

lemma trim_square (h : ∑ d ∈ S, (g d)^2 ≤ S.card * B) (hδ : 0 < δ) :
    ∃ E : Finset ℕ, DensePart δ E S ∧ ∀ d ∈ E, (g d)^2 ≤ B/δ := by
  let P := S.filter fun d => B/δ < (g d)^2
  have he : (P.card:ℝ) ≤ δ*S.card := excessive _ (fun d _ => sq_nonneg _) hδ h
  refine ⟨S \ P,⟨sdiff_subset,?_⟩,?_⟩
  · have hs : (S.card:ℝ) ≤ (S \ P).card + (P.card:ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card (s:=S) (t:=P)
    linarith
  · intro d hd
    exact le_of_not_gt fun hn => (mem_sdiff.mp hd).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hd).1,hn⟩)

theorem RowMean.trim_intervals (hs : RowMean U S W) (hw : 0 ≤ W) (C : ℝ) (q : ℕ)
    (hx : 1 ≤ X) (hy : Y ≤ N) (hn : 2 ≤ N) (hδ : 0 < δ) :
    ∃ E : Finset ℕ, DensePart δ E S ∧
      ∀ d ∈ E, (spanBill C q U X Y d)^2 ≤
        spanSize X Y^2 * (tailFactor C W * clockLog (N+3) / X) / (δ/2) ∧
        (ribbon C q U d N)^2 ≤ (tailFactor C W * clockLog (N+3) / N) / (δ/2) := by
  obtain ⟨J,hJ,hj⟩ := trim_square (hs.interval_energy hw C q hx hy) (half_pos hδ)
  have hh := hs.ribbon_second hw C q (show N < N+1 by omega)
  rw [clip2,max_eq_left hn,mul_div_assoc] at hh
  obtain ⟨K,hK,hk⟩ := trim_square (g:=fun d => ribbon C q U d N) hh (half_pos hδ)
  exact ⟨J ∩ K,⟨Subset.trans inter_subset_left hJ.1,dense_inter hJ.1 hK.1 hJ.2 hK.2⟩,
    fun d hd => ⟨hj d (mem_inter.mp hd).1,hk d (mem_inter.mp hd).2⟩⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveCornerWidthV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

lemma late_clock :
    ∀ᶠ X : ℕ in atTop, clockLog (X^2+3) ≤ 4*Real.log X := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 4),eventually_ge_atTop 3] with X hh hX
  have hu : X^2+3 ≤ X^3 := by
    have h : 3 ≤ X^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (X^2) hX]
  have he := Real.log_le_log (show (0:ℝ) < (X^2+3:ℕ) by positivity)
    (show ((X^2+3:ℕ):ℝ) ≤ (X:ℝ)^3 by exact_mod_cast hu)
  rw [Real.log_pow] at he
  norm_num at he
  unfold clockLog
  push_cast
  change 4 ≤ Real.log X at hh
  linarith

lemma relative_width {A : ℝ} (q : ℕ) [NeZero q] (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ᶠ X : ℕ in atTop, ∀ z : ℝ, 0 ≤ z → z ≤ c*X →
        z^2 * (A * clockLog (X^2+3) / X) / (δ/2) ≤ (meshScale q X / 100)^2 := by
  let b := (q.totient:ℝ)⁻¹
  have hb : 0 < b := inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))
  let c := min 1 (Real.sqrt (b*(δ/2) / (40000*(A+1))))
  have hc : 0 < c := by unfold c;positivity
  have hc' : c^2*(40000*A) ≤ b*(δ/2) := by
    have hv := pow_le_pow_left₀ hc.le (min_le_right 1 (Real.sqrt (b*(δ/2) / (40000*(A+1))))) 2
    rw [Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity : 0 < 40000*(A+1))] at hv
    exact (mul_le_mul_of_nonneg_left (by linarith : 40000*A ≤ 40000*(A+1))
      (sq_nonneg c)).trans hv
  refine ⟨c,hc,min_le_left _ _,?_⟩
  filter_upwards [late_clock,eventually_ge_atTop 2] with X ht hX
  intro z hz hz'
  have hl := Real.log_natCast_nonneg X
  have hx : (0:ℝ) < X := by positivity
  have hu := clockLog_pos (X^2+3)
  have he : (meshScale q X)^2 = b*X*Real.log X := Real.sq_sqrt (by positivity)
  rw [div_pow,he]
  apply (div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hz hz' 2)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hA) hx.le)
    (by positivity) (sq_nonneg _)) (half_pos hδ).le).trans
  rw [div_le_iff₀ (half_pos hδ),←mul_div_assoc,div_le_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_right hc' (show 0 ≤ (X:ℝ)^2*Real.log X by positivity)]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveCornerRemainderV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

lemma level_price (d q : ℕ) [Fact d.Prime] [NeZero q] (hc : PowerCap C)
    (hu : 2 ≤ U) (hk : k ≤ U) :
    |signedLevel d q k| ≤ |signedLevel d q U| + ribbon C q U d k := by
  have ht : |signedLevel d q U - signedLevel d q k| ≤ ribbon C q U d k := by
    rw [signedLevel,signedLevel,residual_sub]
    exact ribbon_ok hc hu hk d q
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).2,neg_le_abs (signedLevel d q U)],
    by linarith [(abs_le.mp ht).1,le_abs_self (signedLevel d q U)]⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveCornerApproxV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

lemma short_fourths (hc : 0 < c) :
    ∀ᶠ r : ℕ in atTop, r^4 ≤ (r+1)^4 ∧ (r+1)^4 ≤ (r^4)^2 ∧
      spanSize (r^4) ((r+1)^4) ≤ c*(↑(r^4:ℕ):ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (16/c),
    eventually_ge_atTop 2] with r hr h
  have hl : r^4 ≤ (r+1)^4 := Nat.pow_le_pow_left (Nat.le_succ _) _
  refine ⟨hl,?_,?_⟩
  · rw [←pow_mul,show 4*2=2*4 by decide,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  · have ht : 16 ≤ (r:ℝ)*c := (div_le_iff₀ hc).mp hr
    rw [spanSize,Nat.card_Icc,Nat.cast_sub (by omega)]
    push_cast
    have h₁ : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have h₂ : (r:ℝ) ≤ (r:ℝ)^2 := by nlinarith
    have h₃ : (r:ℝ)^2 ≤ (r:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg r)]
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right ht (show 0 ≤ (r:ℝ)^3 by positivity)]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveCornerDirectionV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open AegisOmega.ClassSupply
variable {S F P : Finset ℕ} {p X Y M N : ℕ} {L W t : ℝ}
open ArithmeticFunction
variable {a : ZMod M} [NeZero M] {R C F₀ : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {T Y₀ : ℕ} {s : ℝ}
variable {z v : ℕ → Bool} {I : Finset ℕ} {A H σ Z V x : ℝ}
variable {k m j : ℕ} {u : ZMod M → ℝ} {g : ℕ → ℝ} {c : ℝ}
open scoped Classical
variable {D : ℕ → Nat.Primes} {i n : ℕ}
variable {w : ℕ → ℝ} {F : ZMod M → ℝ → ℝ} {f : ℝ → ℝ} {r l : ℕ} {y : ℝ}
open scoped Topology

lemma share_meets {J D : Finset ℕ} (hJ : J ⊆ D)
    (hj : (c+δ)*D.card < (J.card:ℝ)) (hS : DensePart δ S D) :
    c*D.card < ((S ∩ J).card:ℝ) := by
  have h : (S.card:ℝ) + J.card ≤ (D.card:ℝ) + (S ∩ J).card := by
    have h' : S.card + J.card ≤ D.card + (S ∩ J).card := by
      rw [←card_union_add_card_inter]
      exact Nat.add_le_add_right (card_le_card (union_subset hS.1 hJ)) _
    exact_mod_cast h'
  linarith only [hj,h,hS.2]

end AegisOmega.KernelMean.Packet.Dyadic
end
end
