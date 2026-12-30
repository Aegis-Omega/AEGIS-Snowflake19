/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Directions

/-! Divisor inversion and the sharp row bound. -/

@[expose] public section

/- AegisSieveFormMoebiusV1 -/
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
open ArithmeticFunction

def unitCost : ArithmeticFunction ℤ := (moebius.pmul moebius) * zeta

def fullCost : ArithmeticFunction ℤ := unitCost * zeta

lemma unitCost_eq (k : ℕ) : unitCost k = ∑ n ∈ k.divisors, |moebius n| := by
  rw [unitCost,coe_mul_zeta_apply]
  exact sum_congr rfl fun n _ => by rw [pmul_apply,←sq,moebius_sq,abs_moebius]

lemma fullCost_eq (k : ℕ) : fullCost k = ∑ n ∈ k.divisors, unitCost n := by
  rw [fullCost,coe_mul_zeta_apply]

lemma fullCost_mul : IsMultiplicative fullCost :=
  ((isMultiplicative_moebius.pmul isMultiplicative_moebius).mul
    isMultiplicative_zeta.natCast).mul isMultiplicative_zeta.natCast

lemma unitCost_one : unitCost 1 = 1 := by
  simp [unitCost_eq]

lemma unitCost_on_power (hp : p.Prime) (k : ℕ) : unitCost (p^(k+1)) = 2 := by
  rw [unitCost_eq,Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero => norm_num [sum_range_succ,moebius_apply_one,moebius_apply_prime hp]
  | succ k ih =>
    rw [sum_range_succ,ih,moebius_apply_prime_pow hp (by omega),ite_eq_right (by omega)]
    norm_num

theorem fullCost_on_power (hp : p.Prime) (k : ℕ) :
    fullCost (p^k) = 2*(k:ℤ)+1 := by
  rw [fullCost_eq,Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero => simp [unitCost_one]
  | succ k ih =>
    rw [sum_range_succ,ih,unitCost_on_power hp k,Nat.cast_succ]
    ring

lemma fullCost_prime (hp : p.Prime) : fullCost p = 3 := by
  simpa using fullCost_on_power hp 1

theorem fullCost_bagua : fullCost 9240 = 567 := by
  rw [show (9240:ℕ) = 2^3*3*5*7*11 by rfl,
    fullCost_mul.map_mul_of_coprime (by decide : Nat.Coprime (2^3*3*5*7) 11),
    fullCost_mul.map_mul_of_coprime (by decide : Nat.Coprime (2^3*3*5) 7),
    fullCost_mul.map_mul_of_coprime (by decide : Nat.Coprime (2^3*3) 5),
    fullCost_mul.map_mul_of_coprime (by decide : Nat.Coprime (2^3) 3),
    fullCost_on_power (by decide : Nat.Prime 2) 3,
    fullCost_prime (by decide : Nat.Prime 3),
    fullCost_prime (by decide : Nat.Prime 5),
    fullCost_prime (by decide : Nat.Prime 7),
    fullCost_prime (by decide : Nat.Prime 11)]
  norm_num

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormTableV1 -/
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
open ArithmeticFunction

structure FullLevels (M : ℕ) (l f : Fin m → ℕ) : Prop where
  inj : Function.Injective f
  onto : univ.image f = M.divisors
  label : ∀ i, evenLevel (l i) = 2*f i

variable {f : Fin m → ℕ}

def divisorRow (g : ℕ → ℝ) (n : ℕ) := ∑ i ∈ n.divisors, g i

lemma FullLevels.member (h : FullLevels M l f) (j : Fin m) : f j ∈ M.divisors := by
  rw [←h.onto]
  exact mem_image_of_mem f (mem_univ j)

lemma FullLevels.norm (h : FullLevels M l f) (g : ℕ → ℝ) :
    rowSize (g ∘ f) = ∑ n ∈ M.divisors, |g n| := by
  rw [←h.onto,sum_image h.inj.injOn]
  rfl

theorem FullLevels.column (h : FullLevels M l f) (g : ℕ → ℝ) (j : Fin m) :
    liftCoeff l (g ∘ f) j = divisorRow g (f j) := by
  have hn := (Nat.mem_divisors.mp (h.member j))
  have hp := (Nat.pos_of_mem_divisors (h.member j)).ne'
  have eq : (f j).divisors = M.divisors.filter fun n => n ∣ f j := by
    ext i
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    exact ⟨fun hi => ⟨⟨hi.1.trans hn.1,hn.2⟩,hi.1⟩,fun hi => ⟨hi.2,hp⟩⟩
  rw [divisorRow,eq,sum_filter,←h.onto,sum_image h.inj.injOn,liftCoeff]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply,h.label,Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

theorem bagua_table :
    FullLevels 9240 baguaLevel (fun i => baguaLevel i / 2) := by
  refine ⟨?_,half_set,fun i => (bagua_normal i).trans (bagua_half i).symm⟩
  intro i j e
  apply level_injective
  exact (bagua_half i).symm.trans ((congrArg ((2:ℕ) * ·) e).trans (bagua_half j))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormUpperV1 -/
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
open ArithmeticFunction
variable {f : Fin m → ℕ}

lemma divisor_inverse (g : ℕ → ℝ) (hn : 0 < n) :
    (∑ x ∈ n.divisorsAntidiagonal, (moebius x.1:ℝ) * divisorRow g x.2) = g n :=
  sum_eq_iff_sum_mul_moebius_eq.mp (fun _ _ => rfl) n hn

theorem divisor_abs (g : ℕ → ℝ) (hd : n ∈ M.divisors)
    (h : ∀ k ∈ M.divisors, |divisorRow g k| ≤ B) :
    |g n| ≤ (unitCost n:ℝ) * B := by
  rw [←divisor_inverse g (Nat.pos_of_mem_divisors hd),unitCost_eq,Int.cast_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Nat.sum_divisorsAntidiagonal fun a b => |(moebius a:ℝ) * divisorRow g b|]
  refine sum_le_sum fun i hi => ?_
  have hn := Nat.mem_divisors.mp hd
  have ht : n/i ∈ M.divisors := Nat.mem_divisors.mpr
    ⟨(Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hi).1).trans hn.1,hn.2⟩
  rw [abs_mul,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (h _ ht) (abs_nonneg _)

theorem FullLevels.upper (h : FullLevels M l f) (hm : 0 < m) :
    RowTax l (fullCost M:ℝ) := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨v,hv⟩ := h.inj.hasLeftInverse
  intro w
  let g : ℕ → ℝ := w ∘ v
  have he : g ∘ f = w := funext fun i => congrArg w (hv i)
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => |liftCoeff l w i|) univ_nonempty
  have hb : ∀ k ∈ M.divisors, |divisorRow g k| ≤ |liftCoeff l w j| := by
    intro k hk
    rw [←h.onto] at hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    rw [←h.column g,he]
    exact hj i hi
  refine ⟨j,?_⟩
  rw [show rowSize w = ∑ n ∈ M.divisors, |g n| by rw [←h.norm g,he],
    fullCost_eq,Int.cast_sum,sum_mul]
  exact sum_le_sum fun n hn => divisor_abs g hn hb

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormExtremalV1 -/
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
open ArithmeticFunction

def alternatingRow (n : ℕ) : ℝ := (unitCost n:ℝ) * (liouville n:ℝ)

lemma abs_liouville_real (hn : 0 < n) : |(liouville n : ℝ)| = 1 := by
  rw [liouville_apply hn.ne']
  simp

lemma signed_factor (x y : ℕ) :
    moebius x * liouville y = |moebius x| * liouville (x*y) := by
  by_cases hx : Squarefree x
  · rw [abs_moebius_eq_one_of_squarefree hx,one_mul,liouville_apply_mul,
      moebius_apply_of_squarefree hx,liouville_apply hx.ne_zero]
  · rw [moebius_eq_zero_of_not_squarefree hx,abs_zero,zero_mul,zero_mul]

theorem divisor_alternating (hn : 0 < n) :
    divisorRow alternatingRow n = (liouville n:ℝ) := by
  apply (sum_eq_iff_sum_mul_moebius_eq (f:=alternatingRow)
    (g:=fun n => (liouville n:ℝ))).mpr _ n hn
  intro k _
  rw [Nat.sum_divisorsAntidiagonal fun i j => (moebius i:ℝ) * (liouville j:ℝ),
    alternatingRow,unitCost_eq,Int.cast_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [←Int.cast_mul,←Int.cast_mul,signed_factor,Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1]

lemma abs_alternating (hn : 0 < n) : |alternatingRow n| = (unitCost n:ℝ) := by
  have hs : 0 ≤ unitCost n := by rw [unitCost_eq];exact sum_nonneg fun _ _ => abs_nonneg _
  rw [alternatingRow,abs_mul,abs_liouville_real hn,mul_one,abs_of_nonneg (show (0:ℝ) ≤ ↑(unitCost n) by exact_mod_cast hs)]

theorem FullLevels.sharp {f : Fin m → ℕ} (h : FullLevels M l f) :
    rowSize (alternatingRow ∘ f) = (fullCost M:ℝ) ∧
    ∀ j, |liftCoeff l (alternatingRow ∘ f) j| = 1 := by
  constructor
  · rw [h.norm,fullCost_eq,Int.cast_sum]
    exact sum_congr rfl fun i hi => abs_alternating (Nat.pos_of_mem_divisors hi)
  · intro j
    have hx := Nat.pos_of_mem_divisors (h.member j)
    rw [h.column,divisor_alternating hx,abs_liouville_real hx]

theorem FullLevels.optimal {f : Fin m → ℕ} (h : FullLevels M l f) (hm : 0 < m) :
    RowTax l A ↔ (fullCost M:ℝ) ≤ A := by
  constructor
  · intro ht
    obtain ⟨j,hj⟩ := ht (alternatingRow ∘ f)
    rwa [h.sharp.1,h.sharp.2 j,mul_one] at hj
  · intro hA w
    obtain ⟨j,hj⟩ := h.upper hm w
    exact ⟨j,hj.trans (mul_le_mul_of_nonneg_right hA (abs_nonneg _))⟩

theorem bagua_optimal (A : ℝ) : RowTax baguaLevel A ↔ 567 ≤ A := by
  rw [bagua_table.optimal (by decide),fullCost_bagua]
  norm_num

end AegisOmega.KernelMean.Packet.Dyadic
end
end
