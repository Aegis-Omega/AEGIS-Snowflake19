/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Peaks

/-! Effective levels and simultaneous selection. -/

@[expose] public section

/- AegisSieveLevelLiftV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 780000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}

lemma evenLevel_pos (q : ℕ) [NeZero q] : 0 < evenLevel q :=
  Nat.lcm_pos (by decide) (NeZero.pos q)

theorem unit_pair (hm : M ≠ 0) (hn : 2 ∣ n) :
    ∃ r : ℕ, M.Coprime r ∧ M.Coprime (n*r+1) := by
  let u := fun p : ℕ => if p ∣ n+1 then 2 else 1
  obtain ⟨r,h⟩ := Nat.chineseRemainderOfFinset u (fun i => i) M.primeFactors
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1.ne_zero)
    (fun _ hp _ hq hne => (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr hne)
  have ht (p : ℕ) (hp : p.Prime) (hd : p ∣ M) : ¬p ∣ r ∧ ¬p ∣ n*r+1 := by
    have h₁ : r ≡ u p [MOD p] := h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩)
    rw [h₁.dvd_iff (dvd_refl _),((h₁.mul_left n).add_right 1).dvd_iff (dvd_refl _)]
    by_cases hz : p ∣ n+1
    · rw [show u p = 2 by exact ite_eq_left hz]
      constructor
      · intro h₂
        exact hp.not_dvd_one ((Nat.dvd_add_iff_right (h₂.trans hn)).mpr hz)
      · intro h₂
        have hh : p ∣ (n*2+1)+1 := by
          rw [show n*2+1+1=(n+1)*2 by ring]
          exact dvd_mul_of_dvd_left hz _
        exact hp.not_dvd_one ((Nat.dvd_add_iff_right h₂).mpr hh)
    · simpa only [u,ite_eq_right hz,mul_one] using And.intro hp.not_dvd_one hz
  exact ⟨r,Nat.coprime_of_dvd fun p hp hd => (ht p hp hd).1,
    Nat.coprime_of_dvd fun p hp hd => (ht p hp hd).2⟩

theorem level_unit (hm : M ≠ 0) (hn : 2 ∣ n) :
    ∃ a : ZMod M, IsUnit a ∧
      ∀ p : ℕ, (p:ZMod M) = a → ∀ q : ℕ, q ∣ M → ((p:ZMod q) = 1 ↔ evenLevel q ∣ n) := by
  obtain ⟨r,hr,hu⟩ := unit_pair hm hn
  refine ⟨↑(n*r+1),(ZMod.isUnit_iff_coprime _ _).mpr hu.symm,?_⟩
  intro p hp q hq
  have hz : (p:ZMod q) = ↑(n*r+1) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Nat.ModEq.of_dvd hq ((ZMod.natCast_eq_natCast_iff _ _ _).mp hp))
  rw [hz,←Nat.cast_one (R:=ZMod q),ZMod.natCast_eq_natCast_iff,Nat.ModEq.comm,
    Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel]
  exact ⟨fun h => Nat.lcm_dvd hn ((Nat.Coprime.of_dvd_left hq hr).dvd_of_dvd_mul_right h),
    fun h => dvd_mul_of_dvd_left ((Nat.dvd_lcm_right 2 q).trans h) _⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLevelIncidenceV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 780000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {ι : Type*} {l : ι → ℕ} [∀ i, NeZero (l i)]

theorem level_invert (hl : SeparatesLevels l) (y : ι → ℝ) (I : Finset ι) :
    ∃ h : ι → ℝ, ∀ i ∈ I, (∑ j ∈ I,
      if evenLevel (l i) ∣ evenLevel (l j) then h j else 0) = y i := by
  induction I using Finset.induction_on_min_value (fun i => evenLevel (l i)) with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | insert a I ha hmin ih =>
    obtain ⟨h,hh⟩ := ih
    let z := y a - ∑ j ∈ I, if evenLevel (l a) ∣ evenLevel (l j) then h j else 0
    let g := Function.update h a z
    have he (i : ι) : (∑ j ∈ I, if evenLevel (l i) ∣ evenLevel (l j) then g j else 0) =
        ∑ j ∈ I, if evenLevel (l i) ∣ evenLevel (l j) then h j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      have hn : j ≠ a := by rintro rfl; exact ha hj
      rw [show g j = h j by exact Function.update_of_ne hn z h]
    refine ⟨g,?_⟩
    intro i hi
    rw [sum_insert ha,he]
    rcases mem_insert.mp hi with rfl|hi
    · simp [g,z]
    · have hnd : ¬evenLevel (l i) ∣ evenLevel (l a) := by
        intro hdiv
        have hlt := Nat.le_of_dvd (evenLevel_pos _) hdiv
        have hai : a = i := hl (le_antisymm (hmin i hi) hlt)
        exact ha (hai.symm ▸ hi)
      rw [ite_eq_right hnd,zero_add,hh i hi]

variable [Fintype ι]
end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLevelWeightsV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 780000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
open ArithmeticFunction

def levelWeight (q X p : ℕ) : ℝ := if (p:ZMod q) = 1 then cornerCoeff X p else 0

lemma mesh_top (X q : ℕ) [NeZero q] : meshScale q X ≤ meshScale 1 X := by
  have ht := Nat.totient_pos.mpr (NeZero.pos q)
  rw [meshScale,meshScale,Nat.totient_one,Nat.cast_one,inv_one,one_mul]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (inv_le_one_of_one_le₀
      (by exact_mod_cast ht))) (Real.log_natCast_nonneg _))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLevelAtomV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 780000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {a : ZMod M}

lemma atom_small (a : ZMod M) (Y : ℕ) :
    massP (progress a 0 Y) ≤ massP (bandP 0 Y 1) := by
  refine mass_mono (fun p hp => ?_)
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1,Subsingleton.elim _ _⟩

def atomRate (M : ℕ) : ℝ := (M.totient:ℝ)⁻¹ / 2

lemma atomRate_pos (M : ℕ) [NeZero M] : 0 < atomRate M :=
  half_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))))

theorem atom_lower [NeZero M] (ha : IsUnit a) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      atomRate M * X ≤ massP (progress a (X/k) X) := by
  have hb := atomRate_pos M
  have hf : atomRate M + atomRate M/2 < (M.totient:ℝ)⁻¹ := by
    unfold atomRate at *
    linarith
  filter_upwards [short_mass_small 1 (half_pos hb)] with k hk
  filter_upwards [(theta_pnt ha).eventually (lt_mem_nhds hf),eventually_ge_atTop 1] with X h hx
  have hg : atomRate M + atomRate M/2 < massP (progress a 0 X) / X := by
    simpa only [thetaAvg,mul_one,massP] using h
  have he : massP (progress a 0 X) = massP (progress a 0 (X/k)) +
      massP (progress a (X/k) X) := by
    simp only [massP,progress,sum_filter]
    rw [←sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.div_le_self X k)]
  linarith only [he,(lt_div_iff₀ (by positivity : (0:ℝ)<X)).mp hg,
    (atom_small a (X/k)).trans (hk X)]

variable {ι : Type*} [Fintype ι]
end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLevelBoxV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 780000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} [∀ i, NeZero (l i)] {y : Fin m → ℝ}

lemma lift_mesh (q X : ℕ) [NeZero q] :
    Real.sqrt q.totient * meshScale q X = meshScale 1 X := by
  have ht := Nat.totient_pos.mpr (NeZero.pos q)
  rw [meshScale,meshScale,←Real.sqrt_mul (Nat.cast_nonneg _),Nat.totient_one,Nat.cast_one,inv_one,
    ←mul_assoc,←mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ht.ne')]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLevelFamilyV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 780000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} [∀ i, NeZero (l i)] {y : Fin m → ℝ}

omit [∀ i, NeZero (l i)] in
lemma OnOneCell.post.{u} {J F : ℝ → ℕ → ℕ → Finset ℕ → Prop}
    (h : OnOneCell.{u} ε l J)
    (hp : ∀ c : ℝ, 0 < c → c < 1/64 → ∀ (r U : ℕ) (S : Finset ℕ),
      1 < r → S ⊆ fullWindow ε U → J c r U S → F c r U S) :
    OnOneCell.{u} ε l F := by
  obtain ⟨c,δ,C,L,W,hc,hc',hd,hd',hC,hL,hW,h⟩ := h
  refine ⟨c,δ,C,L,W,hc,hc',hd,hd',hC,hL,hW,?_⟩
  intro Q hQ
  obtain ⟨T,R,hT,hR,h⟩ := h Q hQ
  refine ⟨T,R,hT,hR,?_⟩
  intro σ H β γ hσ hH hβ hγ hγ'
  obtain ⟨A,B,V,Z,hA,hB,hV,hZ,h⟩ := h σ H β γ hσ hH hβ hγ hγ'
  refine ⟨A,B,V,Z,hA,hB,hV,hZ,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with r hr hh
  filter_upwards [hr] with U hU
  intro ι I P a ha N hn hN
  obtain ⟨S,hS,hi,hv,hw,hf,hs⟩ := hU ι I P a ha N hn hN
  exact ⟨S,hS,hi,hv,hw,hf,hp c hc hc' r U S hh hS.inside hs⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLevelDivisorsV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 780000
set_option maxRecDepth 6000

theorem level_injective : Function.Injective baguaLevel := by
  intro a b he
  apply Fin.ext
  rw [←(level_key a).2.2,he,(level_key b).2.2]

theorem bagua_normal (a : Fin 64) : evenLevel (baguaLevel a) = baguaLevel a :=
  Nat.dvd_antisymm (Nat.lcm_dvd (level_key a).1 (dvd_refl _)) (Nat.dvd_lcm_right _ _)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLevelCoverV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 780000

lemma card_half : (9240:ℕ).divisors.card = 64 := by
  rw [show (9240:ℕ) = 8*3*5*7*11 by rfl,
    Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (8*3*5*7) 11),
    Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (8*3*5) 7),
    Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (8*3) 5),
    Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 8 3)]
  decide

lemma bagua_half (a : Fin 64) : 2 * (baguaLevel a / 2) = baguaLevel a :=
  Nat.mul_div_cancel' (level_key a).1

theorem half_set :
    univ.image (fun a => baguaLevel a / 2) = (9240:ℕ).divisors := by
  have hi : Function.Injective fun a => baguaLevel a / 2 := by
    intro a b h
    change baguaLevel a / 2 = baguaLevel b / 2 at h
    apply level_injective
    rw [←bagua_half a,←bagua_half b,h]
  refine eq_of_subset_of_card_le ?_ ?_
  · intro q hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hq
    refine Nat.mem_divisors.mpr ⟨?_,by decide⟩
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < (2:ℕ) by decide)
    rw [bagua_half]
    exact (level_key a).2.1
  · rw [card_half,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLevelWalshV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 780000
open scoped symmDiff

lemma bagua_abs (s i : Fin 64) : |baguaValue s i| = 1 := by
  unfold baguaValue
  split <;> norm_num

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLevelPairV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 780000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}

lemma read64_positive (hr : 1 < r) : 0 < meshScale 1 (r^4) :=
  meshScale_pos (one_lt_pow₀ hr (by decide))

end AegisOmega.KernelMean.Packet.Dyadic
end
end
