/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Bands

/-! Variance and cell motion. -/

@[expose] public section

/- AegisSieveClockSumV1 -/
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

def ripple (q : ℕ) (w : ℕ → ℝ) (n : ℕ) := primeClass q n * w n

lemma ripple_abs (hw : ∀ n, |w n| ≤ 1) (q n : ℕ) :
    |ripple q w n| ≤ vonMangoldt n := by
  have hn := vonMangoldt.residueClass_nonneg (1:ZMod q) n
  rw [ripple,primeClass,abs_mul,abs_of_nonneg hn]
  exact (mul_le_of_le_one_right hn (hw n)).trans (vonMangoldt.residueClass_le _ _)

lemma ripple_prefix (hw : ∀ n, |w n| ≤ 1) (q N : ℕ) :
    |harmonicMass (ripple q w) N| ≤ ClassSupply.full N := by
  unfold harmonicMass pref ClassSupply.full
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun n _ => ?_
  rw [abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (ripple_abs hw q n) (Nat.cast_nonneg _)

lemma full_mono (h : n ≤ m) : ClassSupply.full n ≤ ClassSupply.full m :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h)
    fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveRealMotionV1 -/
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

lemma chev_pos : (0:ℝ) ≤ ClassSupply.chev :=
  add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)

variable [Fact d.Prime] [NeZero q]
end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLocalTailsV1 -/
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

def localTail (k : ℕ) := 8 * ClassSupply.chev * clockLog k / k

lemma clockLog_pos (k : ℕ) : 0 < clockLog k := by
  have := Real.log_natCast_nonneg k
  unfold clockLog;positivity

lemma clockLog_up (hk : 0 < k) : clockLog (2*k) ≤ clockLog k + 1 := by
  rw [clockLog,clockLog,Nat.cast_mul,Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma localTail_pos (k : ℕ) : 0 ≤ localTail k := by
  have := clockLog_pos k
  have := chev_pos
  unfold localTail
  positivity

lemma tail_first (hk : 0 < k) :
    ∑ n ∈ Ioc k (2*k), (harmΛ n)^2 ≤
      2 * ClassSupply.chev * clockLog (2*k) / k := by
  have hp : (0:ℝ) < k := by positivity
  have hl := clockLog_pos (2*k)
  calc
    _ ≤ ∑ n ∈ Ioc k (2*k), vonMangoldt n * (clockLog (2*k) / (k:ℝ)^2) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
      have hg : vonMangoldt n ≤ clockLog (2*k) := vonMangoldt_le_log.trans
        ((Real.log_le_log (Nat.cast_pos.mpr (hk.trans h₁)) (Nat.cast_le.mpr h₂)).trans
          (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)))
      rw [harmΛ,div_pow,sq (vonMangoldt n),mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div₀ hl.le hg (sq_pos_of_pos hp)
        (pow_le_pow_left₀ hp.le (Nat.cast_le.mpr h₁.le) 2)) vonMangoldt_nonneg
    _ ≤ (ClassSupply.chev * (↑(2*k:ℕ):ℝ)) * (clockLog (2*k) / (k:ℝ)^2) := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc_left (Nat.zero_le k)) (fun _ _ _ => vonMangoldt_nonneg)).trans
        (ClassSupply.mass _)) (by positivity)
    _ = _ := by rw [Nat.cast_mul,Nat.cast_ofNat];field_simp

lemma tail_combine (hk : 0 < k) :
    2 * ClassSupply.chev * clockLog (2*k) / k + localTail (2*k) ≤ localTail k := by
  have hp : (0:ℝ) < k := by positivity
  have hl := mul_le_mul_of_nonneg_left (clockLog_up hk) chev_pos
  have hh := mul_le_mul_of_nonneg_left
    (show 4 ≤ clockLog k from le_add_of_nonneg_right (Real.log_natCast_nonneg k)) chev_pos
  rw [localTail,localTail,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [hl,hh,chev_pos]

theorem local_tail_sq (hk : 0 < k) (N : ℕ) :
    ∑ n ∈ Ioc k N, (harmΛ n)^2 ≤ localTail k := by
  suffices ∀ j, N ≤ k+j → ∑ n ∈ Ioc k N, (harmΛ n)^2 ≤ localTail k from
    this N (Nat.le_add_left _ _)
  intro j
  induction j generalizing k with
  | zero =>
    intro h
    rw [Ioc_eq_empty_of_le (by omega : N ≤ k),sum_empty]
    exact localTail_pos _
  | succ j ih =>
    intro h
    apply le_trans _ (tail_combine hk)
    by_cases hv : 2*k ≤ N
    · rw [←sum_Ioc_consecutive _ (by omega : k ≤ 2*k) hv]
      exact add_le_add (tail_first hk) (ih (by omega) (by omega))
    · exact (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (le_of_not_ge hv))
        (fun _ _ _ => sq_nonneg _)).trans ((tail_first hk).trans
          (le_add_of_nonneg_right (localTail_pos _)))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePowerRateV1 -/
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

def PowerCap (C : ℝ) :=
  0 ≤ C ∧ ∀ n : ℕ, ∑ i ∈ Ioc 0 n, (if i.Prime then 0 else vonMangoldt i) ≤
    C * Real.sqrt n

lemma power_cap : ∃ C : ℝ, PowerCap C := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|C|,abs_nonneg _,fun n => ?_⟩
  have h := hC (n:ℝ)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter] at h
  simp only [ite_not] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))

lemma power_first (hc : PowerCap C) (hk : 0 < k) :
    powerTail k (2*k) ≤ 2*C/Real.sqrt k := by
  have hp : (0:ℝ) < k := by positivity
  have hr := Real.sqrt_pos.mpr hp
  have hh := hc.1
  calc
    _ ≤ ∑ n ∈ Ioc k (2*k), (if n.Prime then 0 else vonMangoldt n) / k := by
      refine sum_le_sum fun n hn => div_le_div_of_nonneg_left ?_ hp
        (Nat.cast_le.mpr (mem_Ioc.mp hn).1.le)
      split <;> first | exact le_rfl | exact vonMangoldt_nonneg
    _ ≤ C * Real.sqrt (↑(2*k:ℕ):ℝ) / k := by
      rw [←sum_div]
      refine div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc_left (Nat.zero_le k)) ?_).trans (hc.2 _)) hp.le
      intro i _ _
      split <;> first | exact le_rfl | exact vonMangoldt_nonneg
    _ ≤ _ := by
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num)]
      rw [div_le_div_iff₀ hp hr]
      have ht : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
      rw [mul_assoc C, mul_assoc (Real.sqrt 2),Real.mul_self_sqrt hp.le]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hh) hp.le]

lemma power_combine (hc : PowerCap C) (hk : 0 < k) :
    2*C/Real.sqrt k + 8*C/Real.sqrt (↑(2*k:ℕ):ℝ) ≤ 8*C/Real.sqrt k := by
  have h₀ := Real.sqrt_pos.mpr (show (0:ℝ) < k by positivity)
  have h₁ : 4/3 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
  have h₂ : 0 < Real.sqrt 2 := by positivity
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num),←div_div,←add_div]
  refine div_le_div_of_nonneg_right ?_ h₀.le
  rw [←le_sub_iff_add_le',div_le_iff₀ h₂]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.1]

theorem power_rate (hc : PowerCap C) (hk : 0 < k) (N : ℕ) :
    powerTail k N ≤ 8*C/Real.sqrt k := by
  have hpos (n : ℕ) : 0 ≤ 8*C/Real.sqrt n := by have := hc.1;positivity
  suffices ∀ j, N ≤ k+j → powerTail k N ≤ 8*C/Real.sqrt k from
    this N (Nat.le_add_left _ _)
  intro j
  induction j generalizing k with
  | zero =>
    intro h
    rw [powerTail,Ioc_eq_empty_of_le (by omega : N ≤ k),sum_empty]
    exact hpos _
  | succ j ih =>
    intro h
    apply le_trans _ (power_combine hc hk)
    by_cases hv : 2*k ≤ N
    · rw [powerTail,←sum_Ioc_consecutive _ (by omega : k ≤ 2*k) hv]
      exact add_le_add (power_first hc hk) (ih (by omega) (by omega))
    · unfold powerTail
      exact (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (le_of_not_ge hv))
        (fun i _ _ => powers_pos i)).trans ((power_first hc hk).trans
          (le_add_of_nonneg_right (hpos _)))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveTailPriceV1 -/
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

def clip2 (k : ℕ) := max k 2

def clipFee (B : ℝ) := 8*B + 2*ClassSupply.full 2*Real.sqrt 2

def ribbon (B : ℝ) (q U d k : ℕ) :=
  |mid (bandP (clip2 k) U q) d| + clipFee B / Real.sqrt (clip2 k)

lemma clip_pos (k : ℕ) : 0 < clip2 k := lt_of_lt_of_le two_pos (le_max_right k 2)

lemma full_pos (N : ℕ) : 0 ≤ ClassSupply.full N :=
  sum_nonneg fun i _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg i)

lemma clipped_delta (hw : ∀ n, |w n| ≤ 1) (q k : ℕ) :
    |harmonicMass (ripple q w) (clip2 k) - harmonicMass (ripple q w) k| ≤
      2 * ClassSupply.full 2 * Real.sqrt 2 / Real.sqrt (clip2 k) := by
  rcases le_total 2 k with h|h
  · have := full_pos 2
    rw [clip2,max_eq_left h,sub_self,abs_zero];positivity
  rw [clip2,max_eq_right h,Nat.cast_ofNat,mul_div_cancel_right₀ _ (by positivity : Real.sqrt 2 ≠ 0),two_mul]
  exact (abs_sub _ _).trans (add_le_add (ripple_prefix hw q 2)
    ((ripple_prefix hw q k).trans (full_mono h)))

lemma ripple_symbol (q : ℕ) (d : ℕ) [Fact d.Prime] :
    signedClass d q = ripple q (symbol d) := by
  funext n
  rw [signed_eq,ripple,symbol_z]
  rfl

lemma ribbon_ok (hb : PowerCap B) (hu : 2 ≤ U) (hk : k ≤ U) (d q : ℕ) [Fact d.Prime] :
    |harmonicMass (signedClass d q) U - harmonicMass (signedClass d q) k| ≤
      ribbon B q U d k := by
  rw [ripple_symbol]
  have hm : clip2 k ≤ U := max_le hk hu
  have hp := (remove_powers _ (symbol_global d) q hm).trans (power_rate hb (clip_pos k) U)
  have hr := clipped_delta (symbol_global d) q k
  have he : mid (bandP (clip2 k) U q) d = primeBand (symbol d) q (clip2 k) U := rfl
  rw [ribbon,he,clipFee,add_div]
  unfold ripple at hr ⊢
  have hc := le_abs_self (primeBand (symbol d) q (clip2 k) U)
  have hc' := neg_le_abs (primeBand (symbol d) q (clip2 k) U)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hp).1,(abs_le.mp hr).1,hc'],
    by linarith only [(abs_le.mp hp).2,(abs_le.mp hr).2,hc]⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveTailRowsV1 -/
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

def tailFactor (B C : ℝ) := 16*C*ClassSupply.chev + 2*(clipFee B)^2

lemma tailFactor_pos (B : ℝ) (hC : 0 ≤ C) : 0 ≤ tailFactor B C := by
  have := chev_pos
  unfold tailFactor
  positivity

theorem RowMean.ribbon_prime (h : RowMean U S C) (hc : 0 ≤ C) (q k : ℕ) :
    ∑ d ∈ S, (mid (bandP (clip2 k) U q) d)^2 ≤
      S.card * (C * localTail (clip2 k)) := by
  have hp : support (bandP (clip2 k) U q) U := by
    intro p hp
    obtain ⟨hi,hv,_⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    exact ⟨hv,ne_of_gt ((le_max_right _ _).trans_lt h₁),h₂⟩
  refine (h.signs hp harmΛ).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ hc) (Nat.cast_nonneg _))
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
    (local_tail_sq (clip_pos k) U)

lemma clip_clock_le (hk : k < X) : clockLog (clip2 k) ≤ clockLog (X+2) := by
  refine add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr (clip_pos k)) ?_)
  exact Nat.cast_le.mpr (max_le (by omega) (by omega))

theorem RowMean.ribbon_second (h : RowMean U S C) (hc : 0 ≤ C)
    (B : ℝ) (q : ℕ) (hk : k < X) :
    ∑ d ∈ S, (ribbon B q U d k)^2 ≤
      S.card * (tailFactor B C * clockLog (X+2)) / clip2 k := by
  have hm : (0:ℝ) < clip2 k := Nat.cast_pos.mpr (clip_pos k)
  have hl : 1 ≤ clockLog (X+2) := by
    unfold clockLog;linarith [Real.log_natCast_nonneg (X+2)]
  have hp := h.ribbon_prime hc q k
  have ht := mul_le_mul_of_nonneg_left (clip_clock_le hk)
    (show 0 ≤ S.card * C * ClassSupply.chev by have := chev_pos;positivity)
  have hs := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ S.card * (clipFee B)^2 by positivity)
  apply le_trans (b:=∑ d ∈ S, (2*(mid (bandP (clip2 k) U q) d)^2 +
      2*(clipFee B / Real.sqrt (clip2 k))^2))
  · refine sum_le_sum fun d _ => ?_
    let a := mid (bandP (clip2 k) U q) d
    let b := clipFee B / Real.sqrt (clip2 k)
    change (|a| + b)^2 ≤ 2*a^2 + 2*b^2
    nlinarith only [sq_nonneg (|a|-b),sq_abs a]
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,div_pow,
    Real.sq_sqrt hm.le,tailFactor]
  unfold localTail at hp
  rw [←mul_div_assoc,←mul_div_assoc] at hp
  rw [le_div_iff₀ hm] at hp
  rw [le_div_iff₀ hm,add_mul,mul_assoc (S.card:ℝ),
    mul_assoc (2:ℝ) ((clipFee B)^2 / clip2 k),div_mul_cancel₀ _ hm.ne']
  linarith only [hp,ht,hs]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveTailAverageV1 -/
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

lemma inverse_root_clip (k : ℕ) :
    1 / Real.sqrt (clip2 k) ≤ 4 * (Real.sqrt (↑(k+1:ℕ):ℝ) - Real.sqrt k) := by
  have hp : (0:ℝ) < clip2 k := Nat.cast_pos.mpr (clip_pos k)
  have ha := Real.sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr
    (show k ≤ clip2 k from le_max_left _ _))
  have hb : (↑(k+1:ℕ):ℝ) ≤ 4*(clip2 k:ℝ) := by exact_mod_cast
    (show k+1 ≤ 4*clip2 k by unfold clip2;omega)
  have hr := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num] at hr
  have he : (Real.sqrt (↑(k+1:ℕ):ℝ) - Real.sqrt k) *
      (Real.sqrt (↑(k+1:ℕ):ℝ) + Real.sqrt k) = 1 := by
    rw [mul_comm,←sq_sub_sq,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),
      Nat.cast_succ,add_sub_cancel_left]
  have hn : 0 ≤ Real.sqrt (↑(k+1:ℕ):ℝ) - Real.sqrt k :=
    sub_nonneg.mpr <| Real.sqrt_le_sqrt <| Nat.cast_le.mpr (Nat.le_succ _)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp),mul_comm (4:ℝ),mul_assoc]
  exact he.symm.le.trans (mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (clip2 k)]) hn)

lemma root_sum_bound (hA : 0 ≤ A) (X : ℕ) :
    ∑ k ∈ range X, Real.sqrt (A / clip2 k) ≤ Real.sqrt A * (4*Real.sqrt X) := by
  have ht : ∑ k ∈ range X, 1 / Real.sqrt (clip2 k) ≤ 4*Real.sqrt X := by
    apply (sum_le_sum fun k _ => inverse_root_clip k).trans
    rw [←mul_sum,sum_range_sub (fun k : ℕ => Real.sqrt k)]
    simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun k _ => by rw [Real.sqrt_div hA,mul_one_div]

def pricePrefix (B : ℝ) (q U X d : ℕ) := ∑ k ∈ range X, ribbon B q U d k

theorem RowMean.prefix_second (h : RowMean U S C) (hc : 0 ≤ C)
    (B : ℝ) (q X : ℕ) :
    ∑ d ∈ S, (pricePrefix B q U X d)^2 ≤
      S.card * ((16*tailFactor B C) * localScale X) := by
  let A := S.card * (tailFactor B C * clockLog (X+2))
  have hA : 0 ≤ A := by
    have := clockLog_pos (X+2)
    have := tailFactor_pos B hc
    unfold A; positivity
  have hr (k : ℕ) (hk : k ∈ range X) :
      ∑ d ∈ S, (ribbon B q U d k)^2 ≤ A / clip2 k :=
    h.ribbon_second hc B q (mem_range.mp hk)
  calc
    _ = ∑ i ∈ range X, ∑ j ∈ range X,
          ∑ d ∈ S, ribbon B q U d i * ribbon B q U d j := by
      simp only [pricePrefix,sq,sum_mul_sum]
      rw [sum_comm (s:=S)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ (∑ k ∈ range X, Real.sqrt (A / clip2 k))^2 := by
      rw [sq,sum_mul_sum]
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      exact (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans
        (mul_le_mul (Real.sqrt_le_sqrt (hr i hi)) (Real.sqrt_le_sqrt (hr j hj))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ ≤ (Real.sqrt A * (4*Real.sqrt X))^2 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (root_sum_bound hA X) _
    _ = _ := by
      rw [mul_pow,Real.sq_sqrt hA,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      unfold A localScale;ring

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveDualSlopeV1 -/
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
variable [Fact d.Prime] [NeZero q]

lemma slopeVariation_nn (d q : ℕ) [Fact d.Prime] [NeZero q] (X : ℕ) : 0 ≤ slopeVariation d q X :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma slopeVariation_grows (d q : ℕ) [Fact d.Prime] [NeZero q] (h : X ≤ Y) :
    slopeVariation d q X ≤ slopeVariation d q Y :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun _ _ _ => abs_nonneg _)

theorem slopeVariation_real (d q : ℕ) [Fact d.Prime] [NeZero q] (hX : 1 ≤ X)
    (hx : 1 ≤ x) (hy : x ≤ (X:ℝ)+1) :
    |x * (primeRem d q x - baseRem q x)| ≤ slopeVariation d q X := by
  obtain ⟨n,hn,hN,ha,hb⟩ := floor_cell hX hx hy
  rw [real_slope_identity hn hN ha hb,abs_neg,slopeVariation]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun k _ => ?_
  obtain ⟨h₁,h₂⟩ := lastWeight_ok ha hb k
  rw [abs_mul,abs_of_nonneg h₁]
  exact mul_le_of_le_one_left (abs_nonneg _) h₂

theorem slopeVariation_volume (d q : ℕ) [Fact d.Prime] [NeZero q] (hn : n ≤ X) :
    |DiscreteZL.Lift.volume d q n - baseVolume q n| ≤ slopeVariation d q X := by
  rw [volume_exact,pref,slopeVariation]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b:=∑ k ∈ Ioc 0 n, |(residualG d q k 1).re|) ?_ ?_
  · exact (sum_congr rfl fun k hk => by rw [step_exact d q (mem_Ioc.mp hk).1,abs_neg]).le
  · exact sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_range.mpr (Nat.lt_succ_of_le ((mem_Ioc.mp hk).2.trans hn)))
      (fun _ _ _ => abs_nonneg _)

lemma residual_sub (d q U k : ℕ) [Fact d.Prime] [NeZero q] :
    (residualG d q U 1).re - (residualG d q k 1).re =
      harmonicMass (signedClass d q) U - harmonicMass (signedClass d q) k := by
  simp only [residualG,class_at_one,Complex.add_re,Complex.ofReal_re,add_sub_add_left_eq_sub]

theorem slopeVariation_pay (hb : PowerCap B) (hu : 2 ≤ U) (hx : X ≤ U)
    (hr : |(residualG d q U 1).re| ≤ b) :
    slopeVariation d q X ≤ (X+1:ℝ)*b + pricePrefix B q U (X+1) d := by
  have hs : (X+1:ℝ)*b = ∑ _k ∈ range (X+1), b := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  rw [hs,pricePrefix,←sum_add_distrib,slopeVariation]
  refine sum_le_sum fun k hk => ?_
  have hh := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hx
  have hl : |(residualG d q U 1).re - (residualG d q k 1).re| ≤ ribbon B q U d k := by
    rw [residual_sub]; exact ribbon_ok hb hu hh d q
  have ht := abs_sub (residualG d q U 1).re
    ((residualG d q U 1).re - (residualG d q k 1).re)
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add hr hl)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveMeanMotionV1 -/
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

lemma variation_eq (d q : ℕ) [NeZero q] [Fact d.Prime] (X : ℕ) :
    measuredVariation d q X = slopeVariation d q X := by
  rw [measuredVariation,dite_eq_left (Fact.out : d.Prime)]

lemma variation_positive (d q : ℕ) [NeZero q] (X : ℕ) :
    0 ≤ measuredVariation d q X := by
  unfold measuredVariation
  split
  · exact @slopeVariation_nn _ _ ⟨by assumption⟩ _ _
  · exact le_rfl

lemma scale_dominates (X : ℕ) : (X:ℝ) ≤ localScale X := by
  have ht : 1 ≤ clockLog (X+2) := by
    unfold clockLog;linarith [Real.log_natCast_nonneg (X+2)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) ht

lemma terminal_paid (hv : 2 ≤ Y) (hr : (U:ℝ)+1 ≤ (Y:ℝ)^(2*α))
    (hX : X ≤ U) :
    ((X+1:ℝ)*(B/(Y:ℝ)^α))^2 ≤ B^2 * localScale (X+1) := by
  have h₀ : (0:ℝ) < Y := by positivity
  have h₁ := Real.rpow_pos_of_pos h₀ α
  have h₂ : (X+1:ℝ) ≤ ((Y:ℝ)^α)^2 := by
    rw [←Real.rpow_natCast _ (2:ℕ),←Real.rpow_mul h₀.le,Nat.cast_ofNat,mul_comm α]
    exact (add_le_add (Nat.cast_le.mpr hX) le_rfl).trans hr
  apply le_trans _ (mul_le_mul_of_nonneg_left (scale_dominates _) (sq_nonneg _))
  rw [Nat.cast_succ,mul_pow,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (show (X+1:ℝ)^2 * B^2 = B^2 * (X+1) * (X+1) by ring).le.trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem variation_mean (h : RowMean Y S C) (hc : 0 ≤ C) (hb : PowerCap b)
    (hv : 2 ≤ Y) (hu : U ≤ Y) (hr : (U:ℝ)+1 ≤ (Y:ℝ)^(2*α))
    (hd : ∀ d ∈ S, d.Prime)
    (h₁ : ∀ d ∈ S, ∀ [Fact d.Prime], ∀ q : ℕ, ∀ [NeZero q], q ≤ Q →
      |(residualG d q Y 1).re| ≤ B/(Y:ℝ)^α) :
    VarianceBound Q U S (2*B^2+32*tailFactor b C) := by
  intro q hq hq' X hX
  let P := pricePrefix b q Y (X+1)
  let a := (X+1:ℝ)*(B/(Y:ℝ)^α)
  have ht := terminal_paid (B:=B) hv hr hX
  have hm := h.prefix_second hc b q (X+1)
  apply le_trans (b:=∑ d ∈ S, (2*(B^2 * localScale (X+1)) + 2*(P d)^2))
  · refine sum_le_sum fun d h' => ?_
    let _ : Fact d.Prime := ⟨hd d h'⟩
    have hg : measuredVariation d q X ≤ a + P d := by
      rw [variation_eq]
      exact slopeVariation_pay hb hv (hX.trans hu) (h₁ d h' q hq')
    exact (pow_le_pow_left₀ (variation_positive _ _ _) hg 2).trans
      (by have he : a^2 ≤ B^2 * localScale (X+1) := ht
          nlinarith only [he,sq_nonneg (a-P d)])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  unfold P
  linarith only [hm]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveVarianceV1 -/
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

theorem local_variance (he : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) (Q : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℕ in atTop, ∃ S : Finset ℕ,
      DensePart δ S (fullWindow ε U) ∧ VarianceBound Q U S B := by
  obtain ⟨p,η,hp,hη,hprod,hle⟩ := exponent_choice he
  obtain ⟨α,hα,ha,_,hpα⟩ := reserve hp (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨_,_,W,_,_,hW,h⟩ := quadratic_sharp hη (half_pos hδ) (by linarith)
  obtain ⟨_,B,_,_,_,hB,_,_,hu⟩ := h Q 1 0 1 α (by norm_num) hα (by linarith)
  obtain ⟨_,L,_,hL,hF⟩ := full_mean he
  obtain ⟨b,hb⟩ := power_cap
  have hh := tailFactor_pos b hW.le
  refine ⟨2*B^2 + 32*tailFactor b W,by positivity,?_⟩
  filter_upwards [hF,small_loss hp.le hη hprod hle hL (half_pos hδ),
    ahead_room hp.le hα ha hpα,(ahead_tendsto hp.le).eventually hu,
    eventually_ge_atTop 2] with U hU hl hr h₁ h₂
  obtain ⟨S,_,hS,hs,_,hw,h'⟩ := h₁ Unit ∅ ∅ (fun _ _ => 0) (by simp [packetSupport])
  have hu' : 1 ≤ U := by omega
  have hv := le_ahead hu' hp.le
  have hd (d : ℕ) (h : d ∈ S) : d.Prime := (in_full.mp (hS h)).2.2.1
  refine ⟨S,⟨Subset.trans hS (ahead_subset hu' hp.le hη hprod),
    retained hδ' (Nat.cast_nonneg _) (hl hU.2.1) hs⟩,
    variation_mean hw hW.le hb (h₂.trans hv) hv hr hd ?_⟩
  intro d hd' _ q hq hq'
  apply (Complex.abs_re_le_norm _).trans
  have he := ((h' d hd').2.2 q hq').1.sharp 1 (one_in_box le_rfl le_rfl)
  have hv' : (0:ℝ) < ahead p U := Nat.cast_pos.mpr (hu'.trans hv)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hv' _),mul_comm]
  exact he

lemma VarianceBound.restrict (hc : 0 ≤ C) (h : VarianceBound Q U P C)
    (hS : DensePart δ S (fullWindow ε U)) (hp : P ⊆ fullWindow ε U)
    (hs : S ⊆ P) (hd : δ < 1) : VarianceBound Q U S (C/(1-δ)) := by
  intro q hq hh X hx
  have hl := (Nat.cast_nonneg (α:=ℝ) (X+1)).trans (scale_dominates _)
  have ht := sub_pos.mpr hd
  have hw : (1-δ)*P.card ≤ (S.card:ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hp)) ht.le).trans hS.2
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
  apply (h q hh X hx).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hw (by positivity :
    0 ≤ C/(1-δ)*localScale (X+1)))
  exact le_of_eq (by field_simp)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveJointVarianceV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 220000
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

def peakEnergy (Q X d : ℕ) : ℝ :=
  ∑ i : Fin Q, (measuredVariation d (i.val+1) X)^2 / localScale (X+1)

lemma scale_pos (X : ℕ) : 0 < localScale (X+1) :=
  lt_of_lt_of_le (by positivity : (0:ℝ)< ↑(X+1:ℕ)) (scale_dominates _)

lemma peakEnergy_nn (Q X d : ℕ) : 0 ≤ peakEnergy Q X d :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (scale_pos _).le

lemma VarianceBound.energy (h : VarianceBound Q U S C) (hX : X ≤ U) :
    ∑ d ∈ S, peakEnergy Q X d ≤ S.card * (Q*C) := by
  unfold peakEnergy
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin Q, S.card * C := by
      refine sum_le_sum fun i _ => ?_
      rw [←sum_div,div_le_iff₀ (scale_pos X),mul_assoc]
      exact h _ i.isLt X hX
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

lemma in_peak [NeZero q] (hq : q ≤ Q) (X d : ℕ) :
    (measuredVariation d q X)^2 / localScale (X+1) ≤ peakEnergy Q X d := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ i =>
    unfold peakEnergy
    have hv := single_le_sum (f:=fun j : Fin Q =>
      (measuredVariation d (j.val+1) X)^2 / localScale (X+1))
      (fun _ _ => div_nonneg (sq_nonneg _) (scale_pos _).le)
      (mem_univ (⟨i,hq⟩ : Fin Q))
    exact hv

def spent (Q : ℕ) (I : Finset ℕ) (X : ℕ → ℕ) (w : ℕ → ℝ) (d : ℕ) :=
  ∑ j ∈ I, w j * peakEnergy Q (X j) d

def Requests (U : ℕ) (I : Finset ℕ) (H : ℕ → ℕ) (w : ℕ → ℝ) :=
  (∀ j ∈ I, H j ≤ U ∧ 0 ≤ w j) ∧ ∑ j ∈ I, w j ≤ 2

variable {Y₁ : ℕ → ℕ}

lemma spent_nn (h : Requests U I Y₁ w) (Q d : ℕ) : 0 ≤ spent Q I Y₁ w d :=
  sum_nonneg fun j hj => mul_nonneg (h.1 j hj).2 (peakEnergy_nn _ _ _)

theorem VarianceBound.total_spent (h : VarianceBound Q U S C) (hc : 0 ≤ C)
    (hw : Requests U I Y₁ w) :
    ∑ d ∈ S, Dyadic.spent Q I Y₁ w d ≤ S.card * (2*Q*C) := by
  unfold Dyadic.spent
  rw [sum_comm]
  apply le_trans (b:=∑ j ∈ I, w j * (S.card * (Q*C)))
  · refine sum_le_sum fun j hj => ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (h.energy (hw.1 j hj).1) (hw.1 j hj).2
  · rw [←sum_mul]
    exact (mul_le_mul_of_nonneg_right hw.2 (by positivity : 0 ≤ S.card * (Q*C))).trans_eq
      (by ring)

lemma single_peak (h : Requests U I Y₁ w) (h' : spent Q I Y₁ w d ≤ A)
    (hj : j ∈ I) [NeZero q] (hq : q ≤ Q) :
    w j * (measuredVariation d q (Y₁ j))^2 ≤ A * localScale (Y₁ j+1) := by
  rw [←div_le_iff₀ (scale_pos _),mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (in_peak hq _ _) (h.1 j hj).2).trans
  exact (single_le_sum (f:=fun k => w k * peakEnergy Q (Y₁ k) d)
    (fun k hk => mul_nonneg (h.1 k hk).2 (peakEnergy_nn _ _ _)) hj).trans h'

theorem VarianceBound.trim (h : VarianceBound Q U S C) (hc : 0 ≤ C) (hδ : 0 < δ)
    (hw : Requests U I Y₁ w) :
    ∃ P : Finset ℕ, DensePart δ P S ∧ ∀ d ∈ P, spent Q I Y₁ w d ≤ 2*Q*C/δ := by
  let E := S.filter fun d => 2*Q*C/δ < spent Q I Y₁ w d
  have he : (E.card:ℝ) ≤ δ*S.card :=
    excessive _ (fun d _ => spent_nn hw Q d) hδ (h.total_spent hc hw)
  refine ⟨S \ E,⟨sdiff_subset,?_⟩,?_⟩
  · have hs : (S.card:ℝ) ≤ (S \ E).card + (E.card:ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card (s:=S) (t:=E)
    linarith
  · intro d hd
    exact le_of_not_gt fun hn => (mem_sdiff.mp hd).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hd).1,hn⟩)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveDepthPriceV1 -/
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

def depthBlock (k : ℕ) := Nat.log 2 (k+1)

def depthPrice (k : ℕ) : ℝ := (2:ℝ)^depthBlock k * bandPrice (depthBlock k)

lemma depth_price_pos (k : ℕ) : 0 < depthPrice k :=
  mul_pos (by positivity) (bandPrice_pos _)

lemma block_card (N j : ℕ) :
    ((range N).filter (fun k => depthBlock k = j)).card ≤ 2^j := by
  have h : (range N).filter (fun k => depthBlock k = j) ⊆
      Ico (2^j-1) (2^(j+1)-1) := by
    intro k hk
    obtain ⟨_,rfl⟩ := mem_filter.mp hk
    have h₁ : 2^depthBlock k ≤ k+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
    have h₂ : k+1 < 2^(depthBlock k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    rw [mem_Ico]
    omega
  have hp : 0 < (2:ℕ)^j := by positivity
  apply (card_le_card h).trans
  rw [Nat.card_Ico,pow_succ];omega

theorem depth_budget (N : ℕ) : ∑ k ∈ range N, 1/depthPrice k ≤ 1 := by
  have hs : ∀ k ∈ range N, depthBlock k ∈ range (N+1) := by
    intro k hk
    exact mem_range.mpr ((Nat.log_le_self 2 (k+1)).trans_lt
      (Nat.succ_lt_succ (mem_range.mp hk)))
  rw [←sum_fiberwise_of_maps_to hs]
  apply le_trans _ (band_budget (N+1))
  refine sum_le_sum fun j _ => ?_
  let T := (range N).filter fun k => depthBlock k = j
  have he (k) (hk : k ∈ T) : 1/depthPrice k = 1/((2:ℝ)^j * bandPrice j) := by
    rw [depthPrice,(mem_filter.mp hk).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  have hb : (T.card:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast block_card N j
  have hp := bandPrice_pos j
  exact (mul_le_mul_of_nonneg_right hb (by positivity :
    0 ≤ 1/((2:ℝ)^j * bandPrice j))).trans_eq (by field_simp)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveManyVarianceV1 -/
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

lemma DensePart.nest {F : Finset ℕ} (h : DensePart (δ/2) S P) (h' : DensePart (δ/2) F S)
    (hd : δ < 1) : DensePart δ F P :=
  ⟨Subset.trans h'.1 h.1,retained hd (Nat.cast_nonneg _) h.2 h'.2⟩

lemma undiluted (he : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) (Q : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℕ in atTop, ∀ (I : Finset ℕ) (Y₁ : ℕ → ℕ)
      (w : ℕ → ℝ), Requests U I Y₁ w →
      ∃ P S : Finset ℕ, DensePart δ S (fullWindow ε U) ∧
        S ⊆ P ∧ P ⊆ fullWindow ε U ∧ VarianceBound Q U P B ∧
        ∀ d ∈ S, spent Q I Y₁ w d ≤ 2*Q*B/(δ/2) := by
  obtain ⟨B,hB,h⟩ := local_variance he (half_pos hδ) (by linarith) Q
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with U hu
  intro I Y₁ w hw
  obtain ⟨P,hP,hv⟩ := hu
  obtain ⟨S,hS,hs⟩ := hv.trim hB.le (half_pos hδ) hw
  exact ⟨P,S,hP.nest hS hδ',hS.1,hP.1,hv,hs⟩

theorem quadratic_variance (he : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C L W : ℝ, 0 < C ∧ 0 < L ∧ 0 < W ∧
    ∀ Q : ℕ, ∃ T R : ℝ, 0 < T ∧ 0 ≤ R ∧
    ∀ σ H β γ : ℝ, 1/2 < β → 0 < γ → γ < σ-1/2 →
      ∃ A B V Z : ℝ, 0 < A ∧ 0 < B ∧ 0 ≤ V ∧ 0 ≤ Z ∧
      ∀ᶠ U : ℕ in atTop, ∀ (ι : Type*) (J : Finset ι)
        (P : Finset ℕ) (a : ι → ℕ → ℂ), packetSupport P U →
        ∀ I Y₁ w, Requests U I Y₁ w →
        ∃ S : Finset ℕ, Pool ε δ U S L W ∧
          Inputs ε σ H β γ Q U S A B V Z ∧
          VarianceBound Q U S T ∧
          (∀ d ∈ S, rows J P a d ≤ C * packetMass J P a) ∧
          ∀ d ∈ S, spent Q I Y₁ w d ≤ R := by
  obtain ⟨C,_,_,hC,_,_,hh⟩ := quadratic_sharp he (half_pos hδ) (by linarith)
  obtain ⟨W,L,hW,hL,hF⟩ := full_mean he
  have hp := sub_pos.mpr hδ'
  refine ⟨C,L/(1-δ),W/(1-δ),hC,by positivity,by positivity,fun Q => ?_⟩
  obtain ⟨T,hT,h⟩ := undiluted he (half_pos hδ) (by linarith) Q
  refine ⟨T/(1-δ),2*Q*T/(δ/2/2),by positivity,by positivity,?_⟩
  intro σ H β γ hβ hγ hγ'
  obtain ⟨A,B,V,Z,hA,hB,hV,hZ,hU⟩ := hh Q σ H β γ hβ hγ hγ'
  refine ⟨A,B,V,Z,hA,hB,hV,hZ,?_⟩
  filter_upwards [hU,hF,h,eventually_ge_atTop 1] with U hu hf hm h₁
  intro ι J P a hP I Y₁ w hw
  obtain ⟨S,_,hS,hs,_,_,h'⟩ := hu ι J P a hP
  obtain ⟨D,E,hE,hd,hd',hv,he'⟩ := hm I Y₁ w hw
  have hc := dense_inter hS hE.1 hs hE.2
  have ht : 0 < ((fullWindow ε U).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hf.1)
  have hi : (S ∩ E).Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hp ht).trans_le hc))
  have hsub : S ∩ E ⊆ fullWindow ε U := Subset.trans inter_subset_left hS
  refine ⟨S ∩ E,⟨hi,hsub,hc,transfer_supply h₁ hδ' hL hf.2.1 hc,
    hf.2.2.restrict hsub hδ' hW.le hc⟩,?_,hv.restrict hT.le ⟨hsub,hc⟩ hd'
    (Subset.trans inter_subset_right hd) hδ',?_,fun d h => he' d (mem_inter.mp h).2⟩
  · exact fun d h => ⟨(h' d (mem_inter.mp h).1).1,(h' d (mem_inter.mp h).1).2.2⟩
  · exact fun d h => (h' d (mem_inter.mp h).1).2.1

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFocusDepthV1 -/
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

def depthEnd (U k : ℕ) := min U (2^(k+1))

def focusAt (U X : ℕ) : ℕ → ℕ
| 0 => X
| k+1 => depthEnd U k

def focusWeight : ℕ → ℝ
| 0 => 1
| k+1 => 1/depthPrice k

def spentAt (Q U X d : ℕ) :=
  spent Q (range (U+2)) (focusAt U X) focusWeight d

lemma focus_request (hX : X ≤ U) :
    Requests U (range (U+2)) (focusAt U X) focusWeight := by
  constructor
  · intro j _
    cases j with
    | zero => exact ⟨hX,zero_le_one⟩
    | succ k => exact ⟨min_le_left _ _,div_nonneg zero_le_one (depth_price_pos k).le⟩
  · rw [sum_range_succ']
    change (∑ k ∈ range (U+1), 1/depthPrice k) + 1 ≤ 2
    linarith only [depth_budget (U+1)]

lemma focus_peak (hX : X ≤ U) (h : spentAt Q U X d ≤ R)
    [NeZero q] (hq : q ≤ Q) :
    (measuredVariation d q X)^2 ≤ R * localScale (X+1) := by
  simpa only [focusWeight,focusAt,one_mul] using single_peak (focus_request hX) h
    (mem_range.mpr (show 0 < U+2 by omega)) hq

lemma at_depth (hk : k ≤ U) (hX : X ≤ U) (h : spentAt Q U X d ≤ R)
    [NeZero q] (hq : q ≤ Q) :
    (measuredVariation d q (depthEnd U k))^2 ≤
      R * localScale (depthEnd U k+1) * depthPrice k := by
  have hl := single_peak (focus_request hX) h
    (mem_range.mpr (show k+1 < U+2 by omega)) hq
  rw [focusWeight,focusAt,one_div,←div_eq_inv_mul] at hl
  exact (div_le_iff₀ (depth_price_pos k)).mp hl

lemma depth_window (hn : 1 ≤ n) (hU : n ≤ U) :
    n ≤ depthEnd U (Nat.log 2 n) ∧ depthEnd U (Nat.log 2 n) ≤ 2*n := by
  refine ⟨le_min hU (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le,
    (min_le_right _ _).trans ?_⟩
  rw [pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  exact Nat.pow_log_le_self 2 (by omega)

lemma depth_price (hn : 1 ≤ n) :
    depthPrice (Nat.log 2 n) ≤ 3 * clockLog n * bandPrice (bandNo n) := by
  have hd : depthBlock (Nat.log 2 n) = bandNo n := rfl
  rw [depthPrice,hd]
  apply mul_le_mul_of_nonneg_right _ (bandPrice_pos _).le
  have h₀ : (2:ℝ) ^ bandNo n ≤ depths n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show depths n ≠ 0 by unfold depths; omega)
  have h₂ : (1:ℝ)+1/Real.log 2 ≤ 3 := by
    have h := Real.log_two_gt_d9
    have hh : 0 < Real.log 2 := by linarith
    have : 1 / Real.log 2 ≤ 2 := (div_le_iff₀ hh).mpr (by linarith)
    linarith
  apply h₀.trans
  apply (depths_le hn).trans
  have hh := Real.log_natCast_nonneg n
  unfold clockLog
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1+Real.log n by linarith)]

lemma depth_scale (hn : 1 ≤ n) (hN : N ≤ 2*n) :
    localScale (N+1) ≤ 6*n*clockLog n := by
  have hs : (↑(N+1:ℕ):ℝ) ≤ 3*n := by exact_mod_cast (show N+1 ≤ 3*n by omega)
  have hm : (↑(N+1+2:ℕ):ℝ) ≤ 5*n := by exact_mod_cast (show N+1+2 ≤ 5*n by omega)
  have hl : clockLog (N+1+2) ≤ 2*clockLog n := by
    have hh := Real.log_le_log (by positivity) hm
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    unfold clockLog
    linarith [Real.log_natCast_nonneg n,Real.log_le_sub_one_of_pos (show (0:ℝ)<5 by norm_num)]
  exact (mul_le_mul hs hl (clockLog_pos _).le (by positivity)).trans_eq (by ring)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFocusBoundsV1 -/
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

lemma gauge_nat (n : ℕ) :
    gauge n = Real.sqrt n * clockLog n * ((bandNo n:ℝ)+2) := by
  rw [gauge,Nat.floor_natCast,clockLog]

lemma gauge_sub (hn : 1 ≤ n) (hx : (n:ℝ) ≤ x) : gauge n ≤ gauge x := by
  rw [gauge_nat,gauge]
  have h₀ := Real.log_natCast_nonneg n
  have h₁ := Real.log_le_log (by positivity : (0:ℝ)<n) hx
  have h₂ : bandNo n ≤ bandNo ⌊x⌋₊ :=
    Nat.log_mono_right (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_floor hx)))
  exact mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt hx)
    (add_le_add le_rfl h₁) (clockLog_pos n).le (by positivity))
      (add_le_add (Nat.cast_le.mpr h₂) le_rfl) (by positivity)
        (mul_nonneg (Real.sqrt_nonneg _) (by linarith))

variable [Fact d.Prime] [NeZero q]

lemma slope_focus (hX : X ≤ U) (h : spentAt Q U X d ≤ R) (hq : q ≤ Q) :
    slopeVariation d q X ≤ Real.sqrt (R * localScale (X+1)) := by
  have hh := focus_peak hX h hq
  rw [variation_eq] at hh
  exact Real.le_sqrt_of_sq_le hh

theorem slope_all (hX : X ≤ U) (hr : 0 ≤ R) (h : spentAt Q U X d ≤ R)
    (hq : q ≤ Q) (hn : 1 ≤ n) (hu : n ≤ U) :
    slopeVariation d q n ≤ Real.sqrt (18*R) * gauge n := by
  have hk := (Nat.log_le_self 2 n).trans hu
  obtain ⟨h₁,h₂⟩ := depth_window hn hu
  have ht := at_depth hk hX h hq
  rw [variation_eq] at ht
  have hh := ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left (depth_scale hn h₂) hr)
    (depth_price hn) (depth_price_pos _).le
      (by have := clockLog_pos n;positivity))
  have hp : 0 ≤ Real.sqrt (18*R) * gauge n := by
    rw [gauge_nat];have := clockLog_pos n;positivity
  apply (slopeVariation_grows d q h₁).trans
  apply le_of_sq_le_sq _ hp
  apply hh.trans_eq
  rw [gauge_nat,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 18*R),mul_pow,mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),bandPrice]
  ring

theorem focus_of_spent (hX₀ : 1 ≤ X) (hX : X ≤ U) (hr : 0 ≤ R)
    (h : spentAt Q U X d ≤ R) (hq : q ≤ Q) : Focus q U X d R := by
  have hs := slope_focus hX h hq
  have ha := fun {i : ℕ} (hn : 1 ≤ i) (hu : i ≤ U) => slope_all hX hr h hq hn hu
  refine ⟨hs,fun _ hn hu => ha hn hu,
    fun _ hx hy => (slopeVariation_real d q hX₀ hx hy).trans hs,
    fun _ hn => (slopeVariation_volume d q hn).trans hs,?_,
    fun _ hn hu => (slopeVariation_volume d q le_rfl).trans (ha hn hu)⟩
  intro x hx hy
  obtain ⟨n,hn,hu,hlo,hhi⟩ := floor_cell (hX₀.trans hX) hx hy
  exact (slopeVariation_real d q hn hx hhi).trans ((ha hn hu).trans
    (mul_le_mul_of_nonneg_left (gauge_sub hn hlo) (Real.sqrt_nonneg _)))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveQuadraticFocusV1 -/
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

theorem quadratic_focus (he : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C L W : ℝ, 0 < C ∧ 0 < L ∧ 0 < W ∧
    ∀ Q : ℕ, ∃ T R : ℝ, 0 < T ∧ 0 ≤ R ∧
    ∀ σ H β γ : ℝ, 1/2 < β → 0 < γ → γ < σ-1/2 →
      ∃ A B V Z : ℝ, 0 < A ∧ 0 < B ∧ 0 ≤ V ∧ 0 ≤ Z ∧
      ∀ᶠ U : ℕ in atTop, ∀ (ι : Type*) (J : Finset ι)
        (P : Finset ℕ) (a : ι → ℕ → ℂ), packetSupport P U →
        ∀ X : ℕ, 1 ≤ X → X ≤ U →
        ∃ S : Finset ℕ, Pool ε δ U S L W ∧
          Inputs ε σ H β γ Q U S A B V Z ∧
          VarianceBound Q U S T ∧
          (∀ d ∈ S, rows J P a d ≤ C * packetMass J P a) ∧
          ∀ d ∈ S, ∀ [Fact d.Prime], ∀ q : ℕ, ∀ [NeZero q], q ≤ Q → Focus q U X d R := by
  obtain ⟨C,L,W,hC,hL,hW,h⟩ := quadratic_variance he hδ hδ'
  refine ⟨C,L,W,hC,hL,hW,fun Q => ?_⟩
  obtain ⟨T,R,hT,hR,hq⟩ := h Q
  refine ⟨T,R,hT,hR,?_⟩
  intro σ H β γ hβ hγ hγ'
  obtain ⟨A,B,V,Z,hA,hB,hV,hZ,hU⟩ := hq σ H β γ hβ hγ hγ'
  refine ⟨A,B,V,Z,hA,hB,hV,hZ,?_⟩
  filter_upwards [hU] with U hu
  intro ι J P a hP X hx hX
  obtain ⟨S,hS,hi,hv,hr,hs⟩ := hu ι J P a hP _ _ _ (focus_request hX)
  exact ⟨S,hS,hi,hv,hr,fun d hd _ _ _ hq' => focus_of_spent hx hX hR (hs d hd) hq'⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end
