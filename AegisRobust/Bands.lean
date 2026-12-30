/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Arithmetic

/-! Prime bands, Walsh signs and finite quadrature. -/

@[expose] public section

/- AegisSievePrescribeV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
variable {p n N M : ℕ} {P : Finset ℕ} {b₀ : Bool}

lemma symbol_unit [Fact d.Prime] (hp : p.Prime) (ho : p ≠ 2)
    (hd : d % 18480 = 9239) [Fact p.Prime] :
    symbol d p = (quadraticChar (ZMod p) (-(d:ZMod p)):ℝ) := by
  have hn : ¬2 ∣ p := by
    intro hh
    exact ho ((Nat.dvd_prime hp).mp hh |>.resolve_left (by decide)).symm
  rw [symbol_z]
  change ((chiK d p : ℤ) : ℝ) = _
  rw [TwistBox.legendre_odd (by omega : d%8 = 7) hp.ne_zero,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd p Nat.prime_two).mpr (.inr hn),
    ←jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_neg,Int.cast_natCast]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveThinV1 -/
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

def roof (ε : ℝ) (U : ℕ) := ⌊(U:ℝ)^(2+ε)⌋₊

lemma roof_sq (he : 0 < ε) (hu : 1 ≤ U) : U^2 ≤ roof ε U := by
  have h₁ : (1:ℝ) ≤ U := by exact_mod_cast hu
  apply Nat.le_floor
  rw [Nat.cast_pow,←Real.rpow_natCast _ (2:ℕ),Nat.cast_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFirstMomentV1 -/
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

def fixedClass (a : ZMod M) : Prop :=
  ∀ d : ℕ, ∀ [Fact d.Prime], (d:ZMod M) = a → d%18480 = 9239

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveMiddleV1 -/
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

def mid (P : Finset ℕ) (d : ℕ) := signSum P harmΛ d

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveThetaV1 -/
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
open scoped Topology
variable {f g : ℕ → ℝ} {c : ℝ} {r : ℕ}

def thetaAvg (a : ZMod M) (f : ℕ → ℝ) (X : ℕ) :=
  (∑ d ∈ progress a 0 X, Real.log d * f d) / X

lemma theta_pnt (ha : IsUnit a) :
    Tendsto (thetaAvg a (fun _ => 1)) atTop (𝓝 (M.totient:ℝ)⁻¹) := by
  have hc := (ZMod.isUnit_iff_coprime a.val M).mp
    (show IsUnit (a.val : ZMod M) by rwa [ZMod.natCast_zmod_val])
  have h := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine h.congr fun X => ?_
  have he (d : ℕ) : d ≡ a.val [MOD M] ↔ (d:ZMod M) = a := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  simp only [Function.comp_apply,Nat.floor_natCast,thetaAvg,progress,he,mul_one]

def refineClass (hc : M.Coprime p) (a : ZMod M) (b : ZMod p) : ZMod (M*p) :=
  (ZMod.chineseRemainder hc).symm (a,b)

omit [NeZero M] in
lemma in_refined (hc : M.Coprime p) (a : ZMod M) (b : ZMod p) (d : ℕ) :
    (d:ZMod (M*p)) = refineClass hc a b ↔ (d:ZMod M) = a ∧ (d:ZMod p) = b := by
  let e := ZMod.chineseRemainder hc
  rw [←e.injective.eq_iff,refineClass,map_natCast]
  change ((d:ZMod M),(d:ZMod p)) = e (e.symm (a,b)) ↔ _
  rw [e.apply_symm_apply,Prod.mk.injEq]

omit [NeZero M] in
lemma refine_fixed (hc : M.Coprime p) (h : fixedClass a) (b : ZMod p) :
    fixedClass (refineClass hc a b) := by
  intro d hd hx
  exact h d ((in_refined hc a b d).mp hx).1

omit [NeZero M] in
lemma refine_unit (hc : M.Coprime p) (ha : IsUnit a) {b : ZMod p} (hb : IsUnit b) :
    IsUnit (refineClass hc a b) :=
  (Prod.isUnit_iff.mpr ⟨ha,hb⟩ : IsUnit (a,b)).map (ZMod.chineseRemainder hc).symm

omit [NeZero M] in
lemma theta_split (hc : M.Coprime p) [NeZero p] (a : ZMod M)
    (f : ℕ → ℝ) (X : ℕ) :
    thetaAvg a f X = ∑ b : ZMod p, thetaAvg (refineClass hc a b) f X := by
  simp only [thetaAvg,←sum_div,progress,sum_filter,in_refined]
  rw [sum_comm (s:=univ)]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d.Prime ∧ (d:ZMod M) = a
  · simp [hd.1,hd.2]
  · by_cases hv : d.Prime
    · have hx : (d:ZMod M) ≠ a := fun e => hd ⟨hv,e⟩
      simp [hx]
    · simp [hv]

omit [NeZero M] in
lemma theta_sign (hc : M.Coprime p) (h : fixedClass a) (hp : p.Prime) (ho : p ≠ 2)
    [Fact p.Prime] (b : ZMod p) (f : ℕ → ℝ) (X : ℕ) :
    thetaAvg (refineClass hc a b) (fun d => symbol d p * f d) X =
      (quadraticChar (ZMod p) (-b):ℝ) * thetaAvg (refineClass hc a b) f X := by
  rw [thetaAvg,thetaAvg,←mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨_,hd',hv⟩ := mem_filter.mp hd
  let _ : Fact d.Prime := ⟨hd'⟩
  rw [symbol_unit hp ho (refine_fixed hc h b d hv),((in_refined hc a b d).mp hv).2]
  ring

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveWalshV1 -/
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
open scoped Topology
variable {f g : ℕ → ℝ} {c : ℝ} {r : ℕ}

omit [NeZero M] in
lemma theta_cancel (h : fixedClass a) (hc : M.Coprime p)
    (hp : p.Prime) (ho : p ≠ 2) (c : ℝ)
    (hf : ∀ b : ZMod p, IsUnit b →
        Tendsto (thetaAvg (refineClass hc a b) f) atTop (𝓝 c)) :
    Tendsto (thetaAvg a (fun d => symbol d p * f d)) atTop (𝓝 0) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let w : ZMod p → ℝ := fun b => (quadraticChar (ZMod p) (-b):ℝ)
  have hz : ∑ b : ZMod p, w b = 0 := by
    have hv : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using ho
    apply Eq.trans (Equiv.sum_comp (Equiv.neg (ZMod p))
      (fun b => (quadraticChar (ZMod p) b:ℝ)))
    exact_mod_cast quadraticChar_sum_zero hv
  have ht (b : ZMod p) (_ : b ∈ univ) :
      Tendsto (thetaAvg (refineClass hc a b) (fun d => symbol d p * f d))
        atTop (𝓝 (w b * c)) := by
    have he : thetaAvg (refineClass hc a b) (fun d => symbol d p * f d) =
        fun X => w b * thetaAvg (refineClass hc a b) f X :=
      funext (theta_sign hc h hp ho b f)
    rw [he]
    by_cases hb : b = 0
    · have hw : w b = 0 := by simp [w,hb]
      simp only [hw,zero_mul]
      exact tendsto_const_nhds
    · exact (hf b (isUnit_iff_ne_zero.mpr hb)).const_mul _
  have hu := tendsto_finsetSum univ ht
  rw [←sum_mul,hz,zero_mul] at hu
  exact hu.congr (fun X => (theta_split hc a _ X).symm)

def independentCols (M : ℕ) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ M.Coprime p

omit [NeZero M] in
lemma next_cols (hP : independentCols M P) (hp : p.Prime) (hn : p ∉ P) :
    independentCols (M*p) P := by
  intro r hr
  obtain ⟨h₁,h₂,h₃⟩ := hP r hr
  exact ⟨h₁,h₂,h₃.mul_left ((Nat.coprime_primes hp h₁).mpr (fun e => hn (e.symm ▸ hr)))⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveThetaGramV1 -/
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
open scoped Topology
variable {f g : ℕ → ℝ} {c : ℝ} {r : ℕ}

lemma sq_prime (hp : p.Prime) (hd : d.Prime) :
    symbol d p * symbol d p = 1 - if d = p then 1 else 0 := by
  let _ : Fact d.Prime := ⟨hd⟩
  rw [symbol_at]
  by_cases he : d = p
  · subst p
    simp [legendreSym.eq_zero_iff]
  · have hnd : ((p:ℤ):ZMod d) ≠ 0 := by
      rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
      intro hv
      exact he ((Nat.dvd_prime hp).mp hv |>.resolve_left hd.ne_one)
    rcases legendreSym.eq_one_or_neg_one d hnd with h|h <;> simp [he,h]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveWindowMassV1 -/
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
open scoped Topology
variable {f g : ℕ → ℝ} {c : ℝ} {r : ℕ}
variable {ι : Type*} {J : Finset ι} {D : Finset ℕ} {Fj : ι → Finset ℕ}

lemma roof_late (he : 0 < ε) : Tendsto (roof ε) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with U hu hU
  exact (le_trans hu (by nlinarith : U ≤ U^2)).trans (roof_sq he hU)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFreeBandsV1 -/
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
open scoped Topology
variable {f g : ℕ → ℝ} {c : ℝ} {r : ℕ}
variable {ι : Type*} {J : Finset ι} {D : Finset ℕ} {Fj : ι → Finset ℕ}

def bandP (Y X q : ℕ) := progress (1:ZMod q) Y X

lemma band_above (Y X q p : ℕ) (hp : p ∈ bandP Y X q) : Y < p :=
  (mem_Ioc.mp (mem_filter.mp hp).1).1

lemma band_support (hy : 18480 ≤ Y) (X q : ℕ) : support (bandP Y X q) X := by
  intro p hp
  obtain ⟨hi,hv,_⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
  exact ⟨hv,by omega,h₂⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePowersV1 -/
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

def powerTail (N U : ℕ) := ∑ n ∈ Ioc N U, powers n

def primeBand (f : ℕ → ℝ) (q N U : ℕ) :=
  ∑ p ∈ bandP N U q, harmΛ p * f p

theorem remove_powers (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (q : ℕ) (hu : N ≤ U) :
    |harmonicMass (fun n => primeClass q n * f n) U -
      harmonicMass (fun n => primeClass q n * f n) N - primeBand f q N U| ≤ powerTail N U := by
  unfold harmonicMass pref primeBand bandP progress primeClass
  rw [←sum_Ioc_consecutive _ (Nat.zero_le N) hu,add_sub_cancel_left,sum_filter,
    ←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun n _ => ?_
  dsimp only
  rw [mul_div_right_comm]
  by_cases hn : n.Prime
  · by_cases hv : (n:ZMod q) = 1 <;>
      simp [hn,hv,vonMangoldt.residueClass,powers,harmΛ,Set.indicator]
  · simp only [hn,false_and,ite_false,sub_zero,abs_mul,powers]
    rw [abs_of_nonneg (div_nonneg (vonMangoldt.residueClass_nonneg _ _)
      (Nat.cast_nonneg n))]
    exact (mul_le_of_le_one_right (div_nonneg (vonMangoldt.residueClass_nonneg _ _)
      (Nat.cast_nonneg n)) (hf n)).trans
        (div_le_div_of_nonneg_right (vonMangoldt.residueClass_le _ _) (by positivity))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveRieszAlignmentV1 -/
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
variable [NeZero q] [Fact d.Prime]

lemma one_in_box (hσ : σ ≤ 1) (hh : 0 ≤ H) : (1:ℂ) ∈ box σ H :=
  Complex.mem_reProdIm.mpr ⟨⟨hσ,le_rfl⟩,by simp [hh]⟩

variable {E : Finset ℕ}
end AegisOmega.KernelMean.Packet.Dyadic
end
end
