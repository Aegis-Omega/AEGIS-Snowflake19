/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Levels

/-! Support in every direction. -/

@[expose] public section

/- AegisSieveFormFibresV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}

def plusBits (P : Finset ℕ) (d : ℕ) := P.filter fun p => symbol d p = 1

lemma prime_as_cube (hf : towerFree P) (w : ℕ → ℝ)
    (hd : d.Prime) (h : ∀ p ∈ P, p < d) :
    signSum P w d = cubePoint P w (plusBits P d) := by
  rw [signSum,cubePoint,plusBits,sum_filter,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  by_cases he : symbol d p = 1
  · rw [ite_eq_left he,he];ring
  · have hh := sq_prime (hf p hp).1 hd
    rw [ite_eq_right (h p hp).ne',sub_zero] at hh
    have hn : symbol d p = -1 := by
      rcases mul_eq_zero.mp (show (symbol d p - 1)*(symbol d p + 1) = 0 by nlinarith)
        with e | e
      · exact (he (by linarith)).elim
      · linarith
    rw [ite_eq_right he,hn];ring

def cubeGate (P : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :=
  P.powerset.filter fun a => t ≤ cubePoint P w a

lemma prime_as_gate (hf : towerFree P) (w : ℕ → ℝ) (t : ℝ) (hd : d.Prime)
    (h : ∀ p ∈ P, p < d) :
    plusBits P d ∈ cubeGate P w t ↔ t ≤ signSum P w d := by
  have hp : plusBits P d ⊆ P := filter_subset _ _
  rw [cubeGate,mem_filter,and_iff_right (mem_powerset.mpr hp),prime_as_cube hf w hd h]

def highShare (ε c : ℝ) (U : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : Prop :=
  c * (fullWindow ε U).card <
      (((fullWindow ε U).filter fun d => t ≤ signSum P w d).card:ℝ)

theorem uniform_gates (hf : towerFree P) (ε c : ℝ) :
    ∀ᶠ U : ℕ in atTop, ∀ (w : ℕ → ℝ) (t : ℝ),
    (∀ᶠ V : ℕ in atTop, highShare ε c V P w t) → highShare ε c U P w t := by
  let H (F : Finset (Finset ℕ)) (U : ℕ) :=
    c * (fullWindow ε U).card <
      (((fullWindow ε U).filter fun d => plusBits P d ∈ F).card:ℝ)
  have hu : ∀ᶠ U : ℕ in atTop, ∀ p ∈ P, p ≤ U :=
    by rw [eventually_all_finset]; exact fun p _ => eventually_ge_atTop p
  have he (w : ℕ → ℝ) (t : ℝ) (U : ℕ) (hU : ∀ p ∈ P, p ≤ U) :
      highShare ε c U P w t ↔ H (cubeGate P w t) U := by
    have hh : ((fullWindow ε U).filter fun d => plusBits P d ∈ cubeGate P w t) =
        ((fullWindow ε U).filter fun d => t ≤ signSum P w d) :=
      filter_congr fun d hd => prime_as_gate hf w t (in_full.mp hd).2.2.1
        (fun p hp => lt_of_le_of_lt (hU p hp) (in_full.mp hd).1)
    unfold H highShare
    rw [hh]
  have hh (F : Finset (Finset ℕ)) :
      ∀ᶠ U : ℕ in atTop, (∀ᶠ V : ℕ in atTop, H F V) → H F U := by
    by_cases ha : ∀ᶠ V : ℕ in atTop, H F V
    · exact ha.mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hx => (ha hx).elim
  have hi : ∀ᶠ U : ℕ in atTop, ∀ F ∈ P.powerset.powerset,
      (∀ᶠ V : ℕ in atTop, H F V) → H F U :=
    by rw [eventually_all_finset]; exact fun F _ => hh F
  filter_upwards [hu,hi] with U hU h
  intro w t hg
  apply (he _ _ _ hU).mpr
  apply h _ (mem_powerset.mpr (filter_subset _ _))
  filter_upwards [hu,hg] with V hV h'
  exact (he _ _ _ hV).mp h'

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormDualV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}

def rowWord (w : Fin m → ℝ) (i : Fin m) := decide (0 ≤ w i)

lemma rowSize_pos (hw : w ≠ 0) : 0 < rowSize w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  exact sum_pos' (fun j _ => abs_nonneg _) ⟨i,mem_univ _,abs_pos.mpr hi⟩

lemma dual_row (l : Fin m → ℕ) (w u : Fin m → ℝ) :
    (∑ j, liftCoeff l w j * u j) =
    ∑ i, w i * ∑ j, if evenLevel (l i) ∣ evenLevel (l j) then u j else 0 := by
  simp only [liftCoeff,sum_mul,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [sum_comm]

lemma max_column (hm : 0 < m) (l : Fin m → ℕ) (w u : Fin m → ℝ)
    (hu : ∀ i, (∑ j, if evenLevel (l i) ∣ evenLevel (l j) then u j else 0) =
        wordSign (rowWord w i)) :
    ∃ j, rowSize w ≤ rowSize u * |liftCoeff l w j| := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => |liftCoeff l w j|) univ_nonempty
  have ht (i : Fin m) : w i * wordSign (rowWord w i) = |w i| := by
    by_cases h : 0 ≤ w i
    · simp [rowWord,wordSign,h,abs_of_nonneg h]
    · simp [rowWord,wordSign,h,abs_of_neg (lt_of_not_ge h)]
  have he : (∑ j, liftCoeff l w j * u j) = rowSize w := by
    rw [dual_row]
    exact sum_congr rfl fun i _ => by rw [hu,ht]
  refine ⟨j,?_⟩
  rw [←he]
  refine le_trans (le_abs_self _) ((abs_sum_le_sum_abs _ _).trans ?_)
  unfold rowSize
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hj i (mem_univ _)) (abs_nonneg _)

theorem row_tax [∀ i, NeZero (l i)] (hm : 0 < m) (hl : SeparatesLevels l) :
    ∃ A : ℝ, 0 < A ∧ RowTax l A := by
  choose u hu using fun e : Fin m → Bool => level_invert hl (fun i => wordSign (e i)) univ
  obtain ⟨e,_,he⟩ := exists_max_image univ (fun e => rowSize (u e)) univ_nonempty
  have hx : 0 ≤ rowSize (u e) := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_,add_pos_of_pos_of_nonneg one_pos hx,?_⟩
  intro w
  obtain ⟨j,hj⟩ := max_column hm l w (u (rowWord w)) (fun i => hu _ i (mem_univ _))
  refine ⟨j,hj.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
  exact (he _ (mem_univ _)).trans (le_add_of_nonneg_left zero_le_one)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormPrimeV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}

def rowCoeff (l : Fin m → ℕ) (w : Fin m → ℝ) (X p : ℕ) :=
  ∑ i, w i * levelWeight (l i) X p

def rowCut (l : Fin m → ℕ) (w : Fin m → ℝ) (X N d : ℕ) :=
  ∑ i, w i * cornerLinear (l i) X N d

lemma rowCut_eq (l : Fin m → ℕ) (w : Fin m → ℝ) (X N d : ℕ) :
    signSum (bandP 18480 N 1) (rowCoeff l w X) d = rowCut l w X N d := by
  have single (q : ℕ) : signSum (bandP 18480 N 1) (levelWeight q X) d =
      cornerLinear q X N d := by
    simp only [cornerLinear,signSum,bandP,progress,sum_filter,levelWeight]
    refine sum_congr rfl fun p _ => ?_
    have he : (p:ZMod 1) = 1 := Subsingleton.elim _ _
    by_cases h : p.Prime <;> simp [h,he,ite_mul]
  simp only [rowCut,←single,signSum,rowCoeff,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

def UnitColumns (l : Fin m → ℕ) (a : Fin m → ZMod M) :=
  ∀ j (p : ℕ), (p:ZMod M) = a j → ∀ i,
    ((p:ZMod (l i)) = 1 ↔ evenLevel (l i) ∣ evenLevel (l j))

theorem columns_of_common (hn : M ≠ 0) (hm : ∀ i, l i ∣ M) :
    ∃ a : Fin m → ZMod M, (∀ j, IsUnit (a j)) ∧ UnitColumns l a := by
  choose a hu hh using fun j => level_unit hn (Nat.dvd_lcm_left 2 (l j))
  exact ⟨a,hu,fun j p hp i => hh j p hp _ (hm i)⟩

theorem rowCoeff_at (ha : UnitColumns l a) (w : Fin m → ℝ)
    (j : Fin m) (hp : (p : ZMod M) = a j) :
    rowCoeff l w X p = liftCoeff l w j * cornerCoeff X p := by
  rw [rowCoeff,liftCoeff,sum_mul]
  exact sum_congr rfl fun i _ => by simp only [levelWeight,ha j p hp i,ite_mul,mul_ite,mul_zero,zero_mul]

lemma abs_multiplier (t : ℝ) : ∃ b : ℝ, |b|=1 ∧ b*t = |t| := by
  by_cases hh : 0 ≤ t
  · exact ⟨1,by simp,by rw [one_mul,abs_of_nonneg hh]⟩
  · exact ⟨-1,by simp,by rw [neg_one_mul,abs_of_neg (lt_of_not_ge hh)]⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormHeightV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}

lemma row_atom (h : UnitColumns l a) (j : Fin m) (w : Fin m → ℝ)
    (hb : b*liftCoeff l w j = |liftCoeff l w j|) (p : ℕ) (hp : (p:ZMod M) = a j)
    (hw : (1/2)*Real.log X ≤ cornerCoeff X p) :
    |liftCoeff l w j| * ((1/2)*Real.log X) ≤ b*rowCoeff l w X p := by
  rw [rowCoeff_at h w j hp,←mul_assoc b,hb]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)

theorem atom_height [NeZero M] (hJ : atomRate M * X ≤ J.card * Real.log X) :
    (1/3) * meshScale M X ≤ ((1/2)*Real.log X) * Real.sqrt (3*J.card/2) := by
  apply lifted_height M (by norm_num : (0:ℝ)<1/2) (by norm_num)
  unfold atomRate at hJ
  linarith only [hJ]

def arm (M : ℕ) (A t : ℝ) := 4 * t * A * Real.sqrt M.totient

theorem row_height [NeZero M] (hx : 1 < X) (hJ : atomRate M * X ≤ J.card * Real.log X)
    (hA : 0 < A) (ht : 0 < t) (hL : arm M A t < L) (hB : 0 ≤ B)
    (hs : R ≤ A * B) (hlog : Real.log X ≤ L/6 * meshScale M X) :
    t * R * meshScale 1 X + B*((1/2) * Real.log X) ≤
      L * (B*((1/2) * Real.log X) * Real.sqrt (3*J.card/2)) := by
  have hp := meshScale_pos (q:=M) hx
  have hφ := Nat.totient_pos.mpr (NeZero.pos M)
  unfold arm at hL
  have hl : 0 < L := lt_trans (by positivity) hL
  have hh := mul_le_mul_of_nonneg_left (atom_height hJ) (mul_nonneg hl.le hB)
  have he := mul_le_mul_of_nonneg_left hlog hB
  have hi := mul_le_mul_of_nonneg_right hL.le (mul_nonneg hB hp.le)
  have hz := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ t * Real.sqrt M.totient * meshScale M X by positivity)
  rw [←lift_mesh M X]
  linarith only [hh,he,hi,hz]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormBandV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}

lemma orient_sum (P : Finset ℕ) (u : ℕ → ℝ) (hb : |b|=1) (d : ℕ) :
    b * signSum P (fun p => b * u p) d = signSum P u d := by
  have hs : b*b=1 := by rw [←sq,←sq_abs,hb,one_pow]
  rw [signSum,signSum,mul_sum]
  exact sum_congr rfl fun p _ => by rw [←mul_assoc,←mul_assoc,hs,one_mul]

def BigAtom (a : ZMod M) (X N : ℕ) :=
  ∃ J : Finset ℕ, J ⊆ bandP 18480 N 1 ∧
    (∀ p ∈ J, (p:ZMod M) = a ∧ (1/2)*Real.log X ≤ cornerCoeff X p) ∧
    atomRate M * X ≤ J.card * Real.log X

lemma big_atom [NeZero M] {a : ZMod M} (ha : IsUnit a) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, X ≤ N → BigAtom a X N := by
  obtain ⟨k,hm,hk⟩ := ((atom_lower ha).and (eventually_ge_atTop 1)).exists
  filter_upwards [hm,slice_weight hk (by norm_num : (1/2:ℝ)<1),
    eventually_ge_atTop (18480*k)] with X h hw hx
  intro N hn
  have ht : 18480 ≤ X/k := (Nat.le_div_iff_mul_le hk).mpr hx
  refine ⟨progress a (X/k) X,?_,?_,h.trans (mass_ceiling a (progress_mono a
    (Nat.zero_le (X/k)) le_rfl))⟩
  · intro p hp
    obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht.trans_lt hp₁,hp₂.trans hn⟩,h₂,Subsingleton.elim _ _⟩
  · intro p hp
    obtain ⟨h₁,_,h₂⟩ := mem_filter.mp hp
    exact ⟨h₂,hw _ (mem_Ioc.mp h₁).1 (mem_Ioc.mp h₁).2⟩

lemma row_eventually [NeZero M] (he : 0 < ε) (h : UnitColumns l a)
    (hJ : ∀ j, BigAtom (a j) X N) (htax : RowTax l A) (hA : 0 < A)
    (hx : 1 < X) (hlog : Real.log X ≤ L/6 * meshScale M X) (ht : 0 < t)
    (hL : arm M A t < L) (hc : 0 < c) (hc' : 2*c+L<1) (hw : w ≠ 0) :
    ∀ᶠ U : ℕ in atTop, highShare ε c U (bandP 18480 N 1) (rowCoeff l w X)
      (t * rowSize w * meshScale 1 X) := by
  obtain ⟨j,hj⟩ := htax w
  have hs := rowSize_pos hw
  have hj' : 0 < |liftCoeff l w j| := pos_of_mul_pos_right (hs.trans_le hj) hA.le
  obtain ⟨J,hJP,hp,hJ'⟩ := hJ j
  have hv := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hn : 0 < J.card := by
    have hm := atomRate_pos M
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul] at hJ'
    exact (not_lt_of_ge hJ') (by positivity)
  obtain ⟨b,hb,hb'⟩ := abs_multiplier (liftCoeff l w j)
  have hh (p : ℕ) (ha : p ∈ J) :=
    row_atom h j w hb' p (hp p ha).1 (hp p ha).2
  have ha := row_height hx hJ' hA ht hL hj'.le hj hlog
  have hm := meshScale_pos (q:=1) hx
  have ht' : 0 < t * rowSize w * meshScale 1 X := by positivity
  have hk := signed_band_share (w:=fun p => b * rowCoeff l w X p) he
    (free_band le_rfl N 1) hJP (by positivity) hh ht' hn ha hc hc'
  filter_upwards [hk] with U hu
  simpa only [highShare,orient_sum _ _ hb] using hu b hb

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormUniformV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}

def RowMass (ε c t : ℝ) (l : Fin m → ℕ) (X N U : ℕ) :=
  ∀ w : Fin m → ℝ, w ≠ 0 →
    c * (fullWindow ε U).card <
      (((fullWindow ε U).filter fun d =>
        t * rowSize w * meshScale 1 X ≤ rowCut l w X N d).card:ℝ)

theorem row_law [NeZero M] (he : 0 < ε) (hM : ∀ i, l i ∣ M)
    (htax : RowTax l A) (hA : 0 < A) (ht : 0 < t)
    (hc : 0 < c) (h : 2*c + arm M A t < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, X ≤ N →
      ∀ᶠ U : ℕ in atTop, RowMass ε c t l X N U := by
  obtain ⟨a,ha,hcol⟩ := columns_of_common (NeZero.ne _) hM
  obtain ⟨L,hL,hL'⟩ := exists_between (show arm M A t < 1 - 2*c by linarith)
  have hl : 0 < L := by
    have hp := Nat.totient_pos.mpr (NeZero.pos M)
    exact lt_trans (by unfold arm;positivity) hL
  have hh (j : Fin m) := big_atom (ha j)
  filter_upwards [eventually_all.mpr hh,eventually_ge_atTop 2,
    log_subscale M (by positivity : 0 < L/6)] with X hj hx hlog
  intro N hn
  filter_upwards [uniform_gates (free_band le_rfl N 1) ε c] with U hu
  intro w hw
  have hr := row_eventually he hcol (fun i => hj i N hn) htax hA hx hlog ht
    hL hc (by linarith) hw
  simpa only [highShare,rowCut_eq] using hu _ _ hr

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormMoveV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}

def RowEvents (ε c : ℝ) (l : Fin m → ℕ) (X N U : ℕ) (b : (Fin m → ℝ) → ℝ) :=
  ∀ w : Fin m → ℝ, w ≠ 0 →
    c * (fullWindow ε U).card <
      (((fullWindow ε U).filter fun d =>
        b w * meshScale 1 X ≤ rowCut l w X N d).card:ℝ)

variable [∀ i, NeZero (l i)] [Fact d.Prime]

lemma cell_near [NeZero q] (h :
    NearPeak d q (r^4) ((r+1)^4) N (3*(v*meshScale q (r^4))))
    (hv : 0 < v) (p : CellPick r) :
    |cellValue d q r p - cornerLinear q (r^4) N d| ≤ 3*v*meshScale 1 (r^4) := by
  have hx : 3 * (v * meshScale q (r^4)) ≤ 3*v*meshScale 1 (r^4) := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (mesh_top _ _) (by positivity)
  rcases p with ⟨n,h₁,h₂⟩ | ⟨x,h₁,h₂⟩
  · exact (h.discrete n h₁ h₂).trans hx
  · exact (h.continuous x h₁ h₂).trans hx

theorem observable_error (hv : 0 < v)
    (h : ∀ i, NearPeak d (l i) (r^4) ((r+1)^4) N (3*(v*meshScale (l i) (r^4))))
    (w : Fin m → ℝ) (p : Fin m → CellPick r) :
    |observed l w d r p - rowCut l w (r^4) N d| ≤
      (3*v*rowSize w)*meshScale 1 (r^4) := by
  rw [observed,rowCut,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [rowSize,mul_sum,sum_mul]
  exact sum_le_sum fun i _ => by
    rw [←mul_sub,abs_mul,mul_comm (3*v),mul_assoc]
    exact mul_le_mul_of_nonneg_left (cell_near (h i) hv (p i)) (abs_nonneg _)

theorem observable_pass (hv : 0 < v) (hr : 1 < r)
    (h : ∀ i, NearPeak d (l i) (r^4) ((r+1)^4) N (3*(v*meshScale (l i) (r^4))))
    (p : Fin m → CellPick r) (hg : t+3*v*rowSize w ≤ b)
    (hh : b*meshScale 1 (r^4) ≤ rowCut l w (r^4) N d) :
    t*meshScale 1 (r^4) ≤ observed l w d r p := by
  linarith only [hh,mul_le_mul_of_nonneg_right hg (read64_positive hr).le,
    (abs_le.mp (observable_error hv h w p)).1]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormCommonV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
variable [∀ i, NeZero (l i)]
variable {lo hi : (Fin m → ℝ) → ℝ}

def tracksCell (l : Fin m → ℕ) [∀ i, NeZero (l i)] (i : Fin m) (S : Finset ℕ)
    (r N : ℕ) (v : ℝ) (d : ℕ) : Prop :=
  d ∈ S ∧ ∀ [Fact d.Prime],
    NearPeak d (l i) (r^4) ((r+1)^4) N (3*(v*meshScale (l i) (r^4)))

theorem row_intersect (hm : 0 < m) (hv : 0 < v) (hr : 1 < r)
    (hg : ∀ w, w ≠ 0 → lo w+3*v*rowSize w ≤ hi w)
    (hp : RowEvents ε (c+m*δ) l (r^4) N U hi)
    (hf : ∀ i, ∃ E : Finset ℕ, DensePart δ E (fullWindow ε U) ∧
      ∀ d ∈ E, tracksCell l i S r N v d) :
    RowWins ε c l r U S lo := by
  intro w hw
  have hh : (c+(univ:Finset (Fin m)).card*δ) * (fullWindow ε U).card <
      (((fullWindow ε U).filter fun d =>
      hi w * meshScale 1 (r^4) ≤ rowCut l w (r^4) N d).card:ℝ) := by
    simpa only [card_univ,Fintype.card_fin] using hp w hw
  obtain ⟨E,he,hc,ha⟩ := meet_all univ (fun i => tracksCell l i S r N v)
    (fun i _ => hf i) (filter_subset _ _) hh
  refine ⟨E,fun d hd => (ha d hd ⟨0,hm⟩ (mem_univ _)).1,hc,?_⟩
  intro d hd _ p
  exact observable_pass hv hr (fun i => (ha d hd i (mem_univ _)).2) p (hg w hw)
    (mem_filter.mp (he hd)).2

theorem row_transfer (hm : 0 < m) (hq : ∀ i, l i ≤ Q) (hr : 1 < r)
    (hv : 0 < v) (hδ : 0 < δ) (hδ' : δ < 1)
    (hk : PowerCap K) (hx : 18480 ≤ r^4) (hy : r^4 ≤ (r+1)^4) (hY : (r+1)^4 ≤ N)
    (hU : N ≤ U) (hz : spanSize (r^4) ((r+1)^4) ≤ (↑(r^4:ℕ):ℝ))
    (hs : σ ≤ 1) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hb : ∀ i, PeakBudget K W (δ/2) B γ (r^4) ((r+1)^4) N U (v*meshScale (l i) (r^4)))
    (hS : Pool ε (δ/2) U S L W) (hiS : Inputs ε σ H β γ Q U S A B V Z)
    (hg : ∀ w, w ≠ 0 → lo w+3*v*rowSize w ≤ hi w)
    (hp : RowEvents ε (c+m*δ) l (r^4) N U hi) :
    RowWins ε c l r U S lo := by
  apply row_intersect hm hv hr hg hp
  intro i
  obtain ⟨E,hE,hh⟩ := dense_peak hk (l i) hx hy hY hU hz hs hH hW (half_pos hδ)
    (mul_pos hv (meshScale_pos (show 1 < r^4 by omega))).le (hb i)
    hS.average (fun d hd _ => ((hiS d hd).2 _ (hq i)).1)
  exact ⟨E,DensePart.nest ⟨hS.inside,hS.fraction⟩ hE hδ',fun d hd => ⟨hE.1 hd,hh d hd⟩⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormBudgetV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
variable [∀ i, NeZero (l i)]
variable {lo hi : (Fin m → ℝ) → ℝ}

lemma row_budget (hW : 0 ≤ W) (hδ : 0 < δ) (hv : 0 < v)
    (K : ℝ) (l : Fin m → ℕ) [∀ i, NeZero (l i)] :
    ∃ k₀ : ℕ, ∀ B : ℝ, 0 ≤ B → ∀ᶠ r : ℕ in atTop,
      ∀ k U : ℕ, k₀ ≤ k → k ≤ r^4 → ∀ γ : ℝ, Real.sqrt (↑(r^4:ℕ):ℝ) ≤ (U:ℝ)^γ →
      ∀ i, PeakBudget K W δ B γ (r^4) ((r+1)^4) (k*r^4) U (v*meshScale (l i) (r^4)) := by
  choose ρ hρ hρ' h using fun i => peak_budget (l i) hW hδ hv K
  choose a ha using fun i => exists_nat_ge (1/ρ i^2)
  refine ⟨max 16 (∑ i, a i),?_⟩
  intro B hB
  have ht := tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0) (α:=ℕ)
  have hp (i : Fin m) := ht.eventually (h i B hB)
  filter_upwards [eventually_all.mpr hp,eventually_all.mpr (fun i => short_fourths (hρ i)),
    eventually_ge_atTop 2] with r hb hs hr
  intro k U hk hk' γ hu i
  have hx : (r+1)^4 ≤ k*r^4 := by
    calc
      _ ≤ (2*r)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16*r^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((le_max_left _ _).trans hk)
  have hm : 1 ≤ ρ i^2 * (k:ℝ) := by
    rw [mul_comm]
    refine (div_le_iff₀ (sq_pos_of_pos (hρ i))).mp ((ha i).trans (Nat.cast_le.mpr ?_))
    exact (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      ((le_max_right _ _).trans hk)
  refine hb i _ _ _ γ (hs i).1 hx (by rw [sq];exact Nat.mul_le_mul_right _ hk')
    (hs i).2.2 ?_ hu
  rw [Nat.cast_mul,←mul_assoc]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) hm

def RowReady (ε δ c σ H β γ : ℝ) (l : Fin m → ℕ) [∀ i, NeZero (l i)]
    (Q r U : ℕ) (C L W T R A B V Z : ℝ) (a : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ (ι : Type*) (J : Finset ι) (P : Finset ℕ) (f : ι → ℕ → ℂ), packetSupport P U →
    ∀ N : ℕ, 1 ≤ N → N ≤ U →
      ∃ S : Finset ℕ, Pool ε (δ/2) U S L W ∧ Inputs ε σ H β γ Q U S A B V Z ∧
        VarianceBound Q U S T ∧ (∀ d ∈ S, rows J P f d ≤ C * packetMass J P f) ∧
        (∀ d ∈ S, ∀ [Fact d.Prime], ∀ q : ℕ, ∀ [NeZero q], q ≤ Q → Focus q U N d R) ∧
        RowWins ε c l r U S a

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormRangeV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
variable [∀ i, NeZero (l i)]
variable {lo hi : (Fin m → ℝ) → ℝ}

theorem row_ready.{u} (he : 0 < ε) (hm : 0 < m) (hδ : 0 < δ) (hδ' : δ < 1)
    (hv : 0 < v) (l : Fin m → ℕ) [∀ i, NeZero (l i)] :
    ∃ C L W : ℝ, 0 < C ∧ 0 < L ∧ 0 < W ∧ ∃ k₀ : ℕ,
    ∀ Q : ℕ, (∀ i, l i ≤ Q) → ∃ T R : ℝ, 0 < T ∧ 0 ≤ R ∧
    ∀ σ H β γ : ℝ, σ ≤ 1 → 0 ≤ H → 1/2 < β → 0 < γ → γ < σ-1/2 →
      ∃ A B V Z : ℝ, 0 < A ∧ 0 < B ∧ 0 ≤ V ∧ 0 ≤ Z ∧
      ∀ᶠ r : ℕ in atTop, ∀ k U : ℕ, k₀ ≤ k → k ≤ r^4 → r^8 ≤ U →
        Real.sqrt (↑(r^4:ℕ):ℝ) ≤ (U:ℝ)^γ →
        ∀ (c : ℝ) (lo hi : (Fin m → ℝ) → ℝ), (∀ w, w ≠ 0 → lo w+3*v*rowSize w ≤ hi w) →
          RowEvents ε (c+m*δ) l (r^4) (k*r^4) U hi →
            RowReady.{u} ε δ c σ H β γ l Q r U C L W T R A B V Z lo := by
  obtain ⟨K,hK⟩ := power_cap
  obtain ⟨C,L,W,hC,hL,hW,h⟩ := quadratic_focus.{u} he (half_pos hδ) (by linarith)
  obtain ⟨k₀,hb⟩ := row_budget hW.le (half_pos hδ) hv K l
  refine ⟨C,L,W,hC,hL,hW,max 16 k₀,?_⟩
  intro Q hq
  obtain ⟨T,R,hT,hR,h⟩ := h Q
  refine ⟨T,R,hT,hR,?_⟩
  intro σ H β γ hs hH hβ hg hg'
  obtain ⟨A,B,V,Z,hA,hB,hV,hZ,hpool⟩ := h σ H β γ hβ hg hg'
  obtain ⟨U₀,hpool⟩ := eventually_atTop.mp hpool
  refine ⟨A,B,V,Z,hA,hB,hV,hZ,?_⟩
  filter_upwards [hb B hB.le,eventually_ge_atTop 18480,eventually_ge_atTop U₀,
    short_fourths one_pos] with r hr hx hu hy
  intro k U hk hk' hU hγ c a b hab hcnt ι J P f hf N hn hN
  have h' := Nat.le_self_pow (by decide : (4:ℕ)≠0) r
  have h'' := Nat.le_self_pow (by decide : (8:ℕ)≠0) r
  have hY : (r+1)^4 ≤ k*r^4 := by
    calc
      _ ≤ (2*r)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16*r^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((le_max_left _ _).trans hk)
  have hh : k*r^4 ≤ U := (Nat.mul_le_mul_right _ hk').trans (by
    rwa [←pow_two,←pow_mul,show 4*2=8 by decide])
  obtain ⟨S,hS,hi,hvar,hrows,hf⟩ := hpool U ((hu.trans h'').trans hU) ι J P f hf N hn hN
  have hb' := hr k U ((le_max_right _ _).trans hk) hk' γ hγ
  exact ⟨S,hS,hi,hvar,hrows,hf,row_transfer hm hq (by omega) hv hδ hδ' hK (hx.trans h')
    hy.1 hY hh (by simpa only [one_mul] using hy.2.2) hs hH hW.le hb' hS hi hab hcnt⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormShareV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
variable [∀ i, NeZero (l i)]
variable {lo hi : (Fin m → ℝ) → ℝ}

lemma row_slack [NeZero M] (hA : 0 < A) (m : ℕ)
    (h : 2*c + arm M A t < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 2*(c+m*δ) + arm M A (t+3*δ) < 1 := by
  let g := (2*(m:ℝ)+12*A*Real.sqrt M.totient)+1
  have hg : 0 < g := by unfold g; positivity
  obtain ⟨δ,hd,hδ⟩ := exists_between
    (lt_min one_pos (div_pos (sub_pos.mpr h) hg))
  refine ⟨δ,hd,(lt_min_iff.mp hδ).1,?_⟩
  have h' := (lt_div_iff₀ hg).mp (lt_min_iff.mp hδ).2
  unfold g arm at h'
  unfold arm
  linarith only [h',hd]

theorem every_row_at.{u} [NeZero M] (he : 0 < ε) (hm : 0 < m)
    (hM : ∀ i, l i ∣ M) (htax : RowTax l A) (hA : 0 < A)
    (hc : 0 < c) (ht : 0 < t) (h : 2*c + arm M A t < 1) :
    OnOneCell.{u} ε l fun _ r U S => RowWins ε c l r U S (fun w => t*rowSize w) := by
  obtain ⟨δ,hd,hd',hδ⟩ := row_slack hA m h
  obtain ⟨C,L,W,hC,hL,hW,k₀,hready⟩ := row_ready.{u} he hm hd hd' hd l
  have law := row_law he hM htax hA (by positivity : 0 < t+3*δ)
    (by positivity : 0 < c+m*δ) hδ
  refine ⟨1/128,δ,C,L,W,by norm_num,by norm_num,hd,hd',hC,hL,hW,?_⟩
  intro Q hq
  obtain ⟨T,R,hT,hR,hh⟩ := hready Q hq
  refine ⟨T,R,hT,hR,?_⟩
  intro σ H β γ hs hH hb hg hg'
  obtain ⟨A',B,V,Z,hA',hB,hV,hZ,hr⟩ := hh σ H β γ hs hH hb hg hg'
  refine ⟨A',B,V,Z,hA',hB,hV,hZ,?_⟩
  let k := max k₀ 1
  have hp := (tendsto_pow_atTop (by decide : (4:ℕ)≠0) (α:=ℕ))
  have hu := (tendsto_rpow_atTop hg).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hp.eventually law,hr,hp.eventually_ge_atTop k] with r hl hr hk
  filter_upwards [hl (k*r^4) (Nat.le_mul_of_pos_left _ (le_max_right k₀ 1)),
    eventually_ge_atTop (r^8),hu.eventually_ge_atTop (Real.sqrt (↑(r^4:ℕ):ℝ))]
    with U hl hU hγ
  exact hr k U (le_max_left _ _) hk hU hγ c _ (fun w => (t+3*δ)*rowSize w)
    (fun w _ => le_of_eq (add_mul _ _ _).symm) hl

end AegisOmega.KernelMean.Packet.Dyadic
end
end
