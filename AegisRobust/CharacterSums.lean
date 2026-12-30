/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Statement

/-! Orthogonality, quadratic characters and weighted row sums. -/

@[expose] public section

/- AegisDyadicCRTV1 -/
section
set_option maxHeartbeats 2900000
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open Finset
variable {p r M U : ℕ}

lemma symbol_at (p : ℕ) [Fact p.Prime] (n : ℕ) :
    symbol p n = (legendreSym p n:ℝ) := by
  simp [symbol,(Fact.out : p.Prime)]

lemma symbol_z (p : ℕ) [Fact p.Prime] (n : ℕ) :
    symbol p n = (quadraticChar (ZMod p) (n:ZMod p):ℝ) := by
  rw [symbol_at,legendreSym,Int.cast_natCast]

lemma symbol_bound (p : ℕ) [Fact p.Prime] (n : ℕ) :
    |symbol p n| ≤ 1 := by
  rw [symbol_at]
  by_cases h : ((n:ℤ):ZMod p) = 0
  · simp [(legendreSym.eq_zero_iff p n).mpr h]
  rcases legendreSym.eq_one_or_neg_one p h with h|h <;> simp [h]

lemma range_eq_mod (M : ℕ) [NeZero M] (g : ZMod M → ℝ) :
    ∑ i ∈ range M, g i = ∑ z : ZMod M, g z := by
  refine sum_bij (fun i _ => (i:ZMod M)) (fun i _ => mem_univ _) ?_ ?_ (fun i _ => rfl)
  · intro i hi j hj hij
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt
      (mem_range.mp hj)] using congrArg ZMod.val hij
  intro z _
  exact ⟨z.val,mem_range.mpr (ZMod.val_lt z),ZMod.natCast_zmod_val z⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveAtomV1 -/
section
noncomputable section
open Finset
namespace AegisOmega.KernelMean.Packet.Dyadic

def pulse (p n : ℕ) : ℝ := if p ∣ n then 1 - (p:ℝ) else 1

def sieveAtom (m n : ℕ) : ℝ := ∏ p ∈ m.primeFactors, pulse p n

def sieveSet (R : ℕ) : Finset ℕ := (Icc 1 R).filter Squarefree

def sieveMass (R : ℕ) : ℝ := ∑ m ∈ sieveSet R, (m:ℝ)⁻¹

def amp (R n : ℕ) : ℝ := ∑ m ∈ sieveSet R, (m:ℝ)⁻¹ * sieveAtom m n

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveOrthogonalV1 -/
section
noncomputable section
open Finset
namespace AegisOmega.KernelMean.Packet.Dyadic
variable {p m l M : ℕ}

private lemma atom_blocks (k M : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ range (k*M), f n = ∑ i ∈ range k, ∑ j ∈ range M, f (M*i+j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, Nat.mul_comm k M]

private lemma pulse_sample (hp : p.Prime) (hc : p.Coprime M) (j : ℕ) (φ : ℝ → ℝ) :
    ∑ i ∈ range p, φ (pulse p (M*i+j)) =
      (p:ℝ)*φ 1 + (φ (1-p) - φ 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f : ZMod p → ℝ := fun z => φ 1 + if z = 0 then φ (1-p) - φ 1 else 0
  have eq (n : ℕ) : f n = φ (pulse p n) := by
    by_cases h : p ∣ n <;> simp [f, pulse, ZMod.natCast_eq_zero_iff, h]
  let hu := (ZMod.isUnit_iff_coprime M p).mpr hc.symm
  let e : Equiv.Perm (ZMod p) := (Units.mulLeft hu.unit).trans (Equiv.addRight j)
  calc
    _ = ∑ i ∈ range p, f (e i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← eq, Nat.cast_add, Nat.cast_mul]
      rfl
    _ = ∑ z : ZMod p, f (e z) := range_eq_mod p (fun z => f (e z))
    _ = ∑ z : ZMod p, f z := Equiv.sum_comp e f
    _ = _ := by simp [f, sum_add_distrib, ZMod.card]

private lemma pulse_factor (hp : p.Prime) (hc : p.Coprime M) (φ : ℝ → ℝ)
    (g : ℕ → ℝ) (hg : ∀ i j, g (M*i+j) = g j) :
    ∑ n ∈ range (p*M), φ (pulse p n) * g n =
      ((p:ℝ)*φ 1 + (φ (1-p) - φ 1)) * ∑ j ∈ range M, g j := by
  rw [atom_blocks, sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [hg]
  rw [← sum_mul, pulse_sample hp hc]

private lemma atom_shift (hd : m ∣ M) (j : ℕ) :
    sieveAtom m (M+j) = sieveAtom m j := by
  refine prod_congr rfl fun q hq => ?_
  simp only [pulse, Nat.dvd_add_right ((Nat.dvd_of_mem_primeFactors hq).trans hd)]

private lemma atom_split (hp : p.Prime) (hc : p.Coprime m) (n : ℕ) :
    sieveAtom (p*m) n = pulse p n * sieveAtom m n := by
  unfold sieveAtom
  rw [hc.primeFactors_mul, prod_union hc.disjoint_primeFactors, hp.primeFactors, prod_singleton]

private lemma atom_missing (hm : Squarefree m) (hl : Squarefree l)
    (hd : ¬ m.primeFactors ⊆ l.primeFactors) :
    ∑ n ∈ range (m*l), sieveAtom m n * sieveAtom l n = 0 := by
  obtain ⟨q, hq, hql⟩ := Finset.not_subset.mp hd
  have hp := Nat.prime_of_mem_primeFactors hq
  have hcl : q.Coprime l := hp.coprime_iff_not_dvd.mpr fun h =>
    hql (hp.mem_primeFactors h hl.ne_zero)
  obtain ⟨v, rfl⟩ := Nat.dvd_of_mem_primeFactors hq
  have hcv := Nat.coprime_of_squarefree_mul hm
  have hc : q.Coprime (v*l) := Nat.coprime_mul_iff_right.mpr ⟨hcv, hcl⟩
  let g := fun n => sieveAtom v n * sieveAtom l n
  have hg (i j : ℕ) : g (v*l*i+j) = g j := by
    unfold g
    rw [atom_shift ((dvd_mul_right v l).trans (dvd_mul_right (v*l) i)),
      atom_shift ((dvd_mul_left l v).trans (dvd_mul_right (v*l) i))]
  rw [Nat.mul_assoc]
  simp_rw [atom_split hp hcv, mul_assoc]
  exact (pulse_factor hp hc id g hg).trans (by simp)

theorem atom_orthogonal {m l : ℕ} (hm : Squarefree m) (hl : Squarefree l) (hne : m ≠ l) :
    ∑ n ∈ range (m*l), sieveAtom m n * sieveAtom l n = 0 := by
  by_cases h : m.primeFactors ⊆ l.primeFactors
  · have h' : ¬ l.primeFactors ⊆ m.primeFactors := by
      intro h'
      apply hne
      calc
        m = ∏ q ∈ m.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hm).symm
        _ = ∏ q ∈ l.primeFactors, q := by rw [Finset.Subset.antisymm h h']
        _ = l := Nat.prod_primeFactors_of_squarefree hl
    rw [Nat.mul_comm]
    simpa only [mul_comm] using atom_missing hl hm h'
  · exact atom_missing hm hl h

theorem atom_diagonal {m : ℕ} (hm : Squarefree m) :
    ∑ n ∈ range m, (sieveAtom m n)^2 ≤ (m:ℝ)^2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 1
    · simp [h, sieveAtom]
    obtain ⟨q, hp, v, rfl⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨hc, _, hv⟩ := Nat.squarefree_mul_iff.mp hm
    have hlt : v < q*v := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt
        (Nat.pos_of_ne_zero hv.ne_zero)
    have hg (i j : ℕ) : (sieveAtom v (v*i+j))^2 = (sieveAtom v j)^2 := by
      rw [atom_shift (dvd_mul_right v i)]
    simp_rw [atom_split hp hc, mul_pow]
    rw [pulse_factor hp hc (fun x => x^2) (fun n => (sieveAtom v n)^2) hg, Nat.cast_mul,
      mul_pow]
    refine mul_le_mul ?_ (ih v hlt hv) (by positivity) (sq_nonneg _)
    nlinarith [Nat.cast_nonneg (α := ℝ) q]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisPureWeightedV1 -/
section
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open Finset

def support (P : Finset ℕ) (U : ℕ) : Prop := ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ U

variable {P : Finset ℕ} {M U : ℕ} {f : ℕ → ℕ}
end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisPureJointV1 -/
section
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open Finset
variable {ι : Type*} (J : Finset ι) {P D : Finset ℕ} {U M d : ℕ}
    (a : ι → ℕ → ℂ)

lemma nonneg (P : Finset ℕ) : 0 ≤ trace J P a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

def classPool (U : ℕ) : Finset ℕ :=
  (Ioc U (U^4)).filter fun d => d.Prime ∧ d % 18480 = 9239

lemma mem_pool_iff : d ∈ classPool U ↔ U < d ∧ d ≤ U^4 ∧ d.Prime ∧ d % 18480 = 9239 := by
  simp only [classPool,mem_filter,mem_Ioc,and_assoc]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveBoundsV1 -/
section
open Finset
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
variable {m l n p r M R t : ℕ}

def unitAtom (m n : ℕ) := (m:ℝ)⁻¹ * sieveAtom m n

lemma sieve_entry (hm : m ∈ sieveSet R) : 0 < m ∧ m ≤ R ∧ Squarefree m := by
  obtain ⟨h,e⟩ := mem_filter.mp hm
  exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,e⟩

lemma sieve_card (R : ℕ) : (sieveSet R).card ≤ R := by
  have h : sieveSet R ⊆ Ioc 0 R := fun m hm =>
    mem_Ioc.mpr ⟨(sieve_entry hm).1,(sieve_entry hm).2.1⟩
  simpa using card_le_card h

lemma mass_ge (hR : 1 ≤ R) : 1 ≤ sieveMass R := by
  have h₁ : 1 ∈ sieveSet R := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hR⟩,squarefree_one⟩
  simpa [sieveMass] using single_le_sum (f:=fun x : ℕ => (x:ℝ)⁻¹) (fun _ _ => by positivity) h₁

lemma amp_prime (hp : p.Prime) (hr : R < p) : amp R p = sieveMass R := by
  refine sum_congr rfl fun m h => ?_
  have he : sieveAtom m p = 1 := by
    refine prod_eq_one fun a ha => ?_
    obtain ⟨h₀,h₁,h₂⟩ := Nat.mem_primeFactors.mp ha
    have hlt : a < p := (Nat.le_of_dvd (Nat.pos_of_ne_zero h₂) h₁).trans_lt
      (lt_of_le_of_lt (sieve_entry h).2.1 hr)
    exact ite_eq_right (fun h => hlt.ne ((Nat.prime_dvd_prime_iff_eq h₀ hp).mp h))
  rw [he,mul_one]

lemma unit_bound (hm : Squarefree m) (n : ℕ) : |unitAtom m n| ≤ 1 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm.ne_zero
  rw [unitAtom,abs_mul,abs_of_pos (inv_pos.mpr hm'),inv_mul_le_iff₀ hm',mul_one,
    sieveAtom,abs_prod]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, (p:ℝ) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro p h
      have hp : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primeFactors.mp h).1.one_lt
      unfold pulse
      split
      · exact abs_le.mpr ⟨by linarith,by linarith⟩
      · simpa using hp.le
    _ = _ := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]

lemma unit_shift (ht : m ∣ t) (n : ℕ) : unitAtom m (t+n) = unitAtom m n := by
  unfold unitAtom sieveAtom
  congr 1
  refine prod_congr rfl fun p h => ?_
  have hp := (Nat.mem_primeFactors.mp h).2.1.trans ht
  simp only [pulse,Nat.dvd_add_right hp]

lemma period_zero (ht : 0 < t) (f : ℕ → ℝ) (hb : ∀ n, |f n| ≤ 1)
    (hs : ∀ n, f (t+n) = f n) (hz : ∑ n ∈ range t, f n = 0) (M : ℕ) :
    |∑ n ∈ range M, f n| ≤ t := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases le_or_gt M t with h|h
    · exact (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum (s:=range M) (fun n _ => hb n)).trans (by simpa using h))
    have e := ih (M-t) (by omega)
    nth_rw 1 [← Nat.add_sub_of_le h.le]
    simp only [sum_range_add,hz,zero_add,hs]
    exact e

lemma period_mass (ht : 0 < t) (f : ℕ → ℝ) (hb : ∀ n, f n ≤ 1)
    (hs : ∀ n, f (t+n) = f n) (hz : ∑ n ∈ range t, f n ≤ 1) (M : ℕ) :
    ∑ n ∈ range M, f n ≤ (M:ℝ) * (t:ℝ)⁻¹ + (t:ℝ) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases le_or_gt M t with h|h
    · exact (sum_le_sum (s:=range M) (fun n _ => hb n)).trans
        (le_add_of_nonneg_of_le (by positivity) (by simpa using h))
    have e := ih (M-t) (by omega)
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    nth_rw 1 [← Nat.add_sub_of_le h.le]
    simp only [sum_range_add,hs]
    apply (add_le_add hz e).trans
    rw [Nat.cast_sub h.le, sub_mul,mul_inv_cancel₀ ht'.ne']
    linarith

lemma square_normalize (hm : Squarefree m) (M : ℕ) :
    ∑ n ∈ range M, unitAtom m n ^ 2 ≤ (M:ℝ)*(m:ℝ)⁻¹ + m := by
  have hp := Nat.pos_of_ne_zero hm.ne_zero
  refine period_mass hp (fun n => unitAtom m n ^ 2) ?_ ?_ ?_ M
  · intro n
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (unit_bound hm _)
  · intro n
    rw [unit_shift (dvd_refl m)]
  · have hp' : 0 < (m:ℝ) := by exact_mod_cast hp
    simp only [unitAtom, mul_pow, ← mul_sum, inv_pow, inv_mul_le_iff₀ (by positivity :
      0 < (m:ℝ)^2),mul_one]
    exact atom_diagonal hm

lemma unit_product {a b : ℝ} (ha : a ≤ 1) (h₀ : 0 ≤ b) (hb : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left h₀ ha).trans hb

lemma off_normalize (hm : Squarefree m) (hl : Squarefree l) (hne : m ≠ l) (M : ℕ) :
    |∑ n ∈ range M, unitAtom m n * unitAtom l n| ≤ (m:ℝ)*l := by
  rw [← Nat.cast_mul]
  have hp : 0 < m*l := Nat.mul_pos (Nat.pos_of_ne_zero hm.ne_zero) (Nat.pos_of_ne_zero hl.ne_zero)
  refine period_zero hp (fun n => unitAtom m n * unitAtom l n) ?_ ?_ ?_ M
  · intro n
    rw [abs_mul]
    exact unit_product (unit_bound hm _) (abs_nonneg _) (unit_bound hl _)
  · intro n
    rw [unit_shift (dvd_mul_right m l),unit_shift (dvd_mul_left l m)]
  · simp only [unitAtom, mul_mul_mul_comm (m:ℝ)⁻¹ _ (l:ℝ)⁻¹,
      ← mul_sum,atom_orthogonal hm hl hne,mul_zero]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveGramV1 -/
section
open Finset
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
variable {R U M p r : ℕ}

lemma amp_expand (R M : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ range M, (amp R n)^2 * f n =
      ∑ m ∈ sieveSet R, ∑ l ∈ sieveSet R, ∑ n ∈ range M,
        (unitAtom m n * unitAtom l n) * f n := by
  simp only [amp,pow_two,sum_mul_sum,unitAtom]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => by rw [sum_comm]

lemma card_error (R : ℕ) : ((sieveSet R).card:ℝ) * ((sieveSet R).card * (R:ℝ)^2) ≤
    (R:ℝ)^4 := by
  have hc : ((sieveSet R).card:ℝ) ≤ R := by exact_mod_cast sieve_card R
  calc
    _ ≤ (R:ℝ) * (R * (R:ℝ)^2) := by gcongr
    _ = _ := by ring

lemma amp_diag (R M : ℕ) : ∑ n ∈ range M, (amp R n)^2 ≤
    (M:ℝ)*sieveMass R + (R:ℝ)^4 := by
  have hx := amp_expand R M (fun _ => 1)
  simp only [mul_one] at hx
  rw [hx]
  calc
    _ ≤ ∑ m ∈ sieveSet R, ∑ l ∈ sieveSet R,
        ((if l = m then (M:ℝ)*(m:ℝ)⁻¹ else 0) + (R:ℝ)^2) := by
      refine sum_le_sum fun m hm => sum_le_sum fun l hl => ?_
      obtain ⟨h₀,h₁,h₂⟩ := sieve_entry hm
      obtain ⟨_,h₃,h₄⟩ := sieve_entry hl
      split_ifs with he
      · subst l
        simp only [←sq]
        have hmr : (m:ℝ) ≤ R := by exact_mod_cast h₁
        have hr : (1:ℝ) ≤ R := by exact_mod_cast h₀.trans_le h₁
        exact (square_normalize h₂ M).trans (add_le_add le_rfl (by nlinarith))
      · rw [zero_add,sq]
        exact (le_abs_self _).trans ((off_normalize h₂ h₄ (Ne.symm he) M).trans (by gcongr))
    _ = (M:ℝ)*sieveMass R + (sieveSet R).card * ((sieveSet R).card * (R:ℝ)^2) := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
      rw [sieveMass,mul_sum]
      congr 1
      exact sum_congr rfl fun m hm => by simp [hm]
    _ ≤ _ := add_le_add le_rfl (card_error _)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveRowsV1 -/
section
open Finset
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
variable {R U M : ℕ} {P D : Finset ℕ}
section
variable {g : ℕ → ℕ → ℝ} {A B : ℝ}

def columnBounds (P : Finset ℕ) (M : ℕ) (g : ℕ → ℕ → ℝ) (A B : ℝ) : Prop :=
  ∀ p ∈ P, ∀ r ∈ P, |∑ n ∈ range M, g p n * g r n| ≤
    (if r = p then A else 0) + B

theorem column_gram (a : ℕ → ℝ) :
    ∑ n ∈ range M, (∑ p ∈ P, a p * g p n)^2 =
      ∑ p ∈ P, ∑ r ∈ P, a p * a r *
        ∑ n ∈ range M, g p n * g r n := by
  simp_rw [pow_two,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun n _ => by ring

lemma column_real (hb : 0 ≤ B) (h : columnBounds P M g A B) (a : ℕ → ℝ) :
    ∑ n ∈ range M, (∑ p ∈ P, a p * g p n)^2 ≤
      (A+P.card*B) * ∑ p ∈ P, a p ^ 2 := by
  rw [column_gram]
  calc
    _ ≤ ∑ p ∈ P, ∑ r ∈ P, ((if r=p then A * a p^2 else 0) +
          |a p| * |a r| * B) := by
      refine sum_le_sum fun p hp => sum_le_sum fun r hr => ?_
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      apply (mul_le_mul_of_nonneg_left (h p hp r hr) (by positivity)).trans
      rw [mul_add]
      split_ifs with he
      · subst r
        rw [← sq, sq_abs]
        exact le_of_eq (by ring)
      · simp
    _ = A * ∑ p ∈ P, a p ^ 2 +
          (∑ p ∈ P, |a p|)^2 * B := by
      simp_rw [sum_add_distrib]
      congr 1
      · rw [mul_sum]
        exact sum_congr rfl fun p hp => by simp [hp]
      · rw [sq (∑ p ∈ P, |a p|), sum_mul_sum]
        simp_rw [sum_mul]
    _ ≤ A * ∑ p ∈ P, a p ^ 2 +
          (P.card * ∑ p ∈ P, a p ^ 2) * B := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ hb
      simpa only [sq_abs] using sq_sum_le_card_mul_sum_sq (s:=P) (f:=fun p => |a p|)
    _ = _ := by ring

lemma column_complex (hb : 0 ≤ B) (h : columnBounds P M g A B) (a : ℕ → ℂ) :
    ∑ n ∈ range M, ‖∑ p ∈ P, a p * (g p n:ℂ)‖^2 ≤
      (A+P.card*B) * ∑ p ∈ P, ‖a p‖ ^ 2 := by
  have e (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  simp only [e,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,sum_add_distrib,mul_add]
  exact add_le_add (column_real hb h (fun p => (a p).re))
    (column_real hb h (fun p => (a p).im))

end
variable {ι : Type*} (J : Finset ι) (a : ι → ℕ → ℂ)
end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- FormalConjecturesUtil.AegisQ20.AegisPolyaVinogradovV1 -/
section
namespace AegisOmega.Twist
open Finset ZMod DirichletCharacter Complex
open scoped ComplexConjugate
noncomputable section
variable {q : ℕ} [NeZero q]

lemma sum_stdAddChar_mul (b : ZMod q) :
    ∑ a : ZMod q, stdAddChar (a * b) = if b = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (isPrimitive_stdAddChar q), ZMod.card]
  split_ifs <;> simp

lemma sum_mul_conj_transform (f : ZMod q → ℂ) :
    ∑ a : ZMod q, (∑ x, f x * stdAddChar (a * x)) * conj (∑ y, f y * stdAddChar (a * y)) =
      q * ∑ x, f x * conj (f x) := by
  have hc (x y : ZMod q) :
      ∑ a : ZMod q, stdAddChar (a * x) * conj (stdAddChar (a * y)) =
        if x = y then (q : ℂ) else 0 := by
    have h (a : ZMod q) :
        stdAddChar (a * x) * conj (stdAddChar (a * y)) = stdAddChar (a * (x - y)) := by
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
    simp_rw [h, sum_stdAddChar_mul, sub_eq_zero]
  calc _ = ∑ a : ZMod q, ∑ x, ∑ y,
        f x * conj (f y) * (stdAddChar (a * x) * conj (stdAddChar (a * y))) := by
        refine sum_congr rfl fun a _ => ?_
        rw [map_sum, sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [map_mul (starRingEnd ℂ)]
        ring
    _ = ∑ x, ∑ y, f x * conj (f y) *
        ∑ a : ZMod q, stdAddChar (a * x) * conj (stdAddChar (a * y)) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
    _ = _ := by
        simp_rw [hc, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_sum]
        exact sum_congr rfl fun x _ => by ring

lemma sum_norm_sq_transform (f : ZMod q → ℂ) :
    ∑ a : ZMod q, ‖∑ x, f x * stdAddChar (a * x)‖ ^ 2 = q * ∑ x, ‖f x‖ ^ 2 := by
  have h := sum_mul_conj_transform f
  simp only [mul_conj, normSq_eq_norm_sq] at h
  exact_mod_cast h

lemma inversion (f : ZMod q → ℂ) (n : ZMod q) :
    ∑ a : ZMod q, stdAddChar (-(a * n)) * ∑ x, f x * stdAddChar (a * x) = q * f n := by
  calc _ = ∑ x, f x * ∑ a : ZMod q, stdAddChar (a * (x - n)) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
        rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
        ring
    _ = _ := by
        simp_rw [sum_stdAddChar_mul, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ,
          ite_true]
        ring

variable {χ : DirichletCharacter ℂ q}

lemma norm_sq_apply (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖χ a‖ ^ 2 = if IsUnit a then 1 else 0 := by
  split_ifs with ha
  · have h := χ.unit_norm_eq_one ha.unit
    rw [IsUnit.unit_spec] at h
    rw [h, one_pow]
  · rw [MulChar.map_nonunit χ ha, norm_zero]
    norm_num

lemma transform_eq (hχ : χ.IsPrimitive) (a : ZMod q) :
    ∑ x, χ x * stdAddChar (a * x) = χ⁻¹ a * gaussSum χ stdAddChar := by
  rw [← gaussSum_mulShift_of_isPrimitive stdAddChar hχ a]
  simp [gaussSum, AddChar.mulShift_apply]

theorem norm_gaussSum_of_isPrimitive (hχ : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar‖ = √q := by
  have hp := sum_norm_sq_transform (χ : ZMod q → ℂ)
  simp_rw [transform_eq hχ, norm_mul, mul_pow, norm_sq_apply, ← sum_mul] at hp
  set U : ℝ := ∑ a : ZMod q, if IsUnit a then (1 : ℝ) else 0
  have hU : 0 < U :=
    lt_of_lt_of_le (by simp)
      (single_le_sum (f := fun a : ZMod q => if IsUnit a then (1 : ℝ) else 0)
        (fun a _ => by split_ifs <;> norm_num) (mem_univ 1))
  have hsq : ‖gaussSum χ stdAddChar‖ ^ 2 = q := by
    have := hp.trans (mul_comm _ _)
    exact mul_left_cancel₀ hU.ne' this
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma mul_apply_eq (hχ : χ.IsPrimitive) (n : ZMod q) :
    (q : ℂ) * χ n = gaussSum χ stdAddChar * ∑ a : ZMod q, χ⁻¹ a * stdAddChar (-(a * n)) := by
  rw [← inversion, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [transform_eq hχ]
  ring

lemma norm_sum_pow_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) (h1 : ζ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, ζ ^ v‖ ≤ 2 / ‖ζ - 1‖ := by
  have hrec : (ζ - 1) * ∑ v ∈ Ioc 0 X, ζ ^ v = ζ ^ (X + 1) - ζ := by
    induction X with
    | zero => simp
    | succ X ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le X), mul_add, ih]
      ring
  have hpos : 0 < ‖ζ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  rw [le_div_iff₀ hpos, mul_comm, ← norm_mul, hrec]
  calc ‖ζ ^ (X + 1) - ζ‖ ≤ ‖ζ ^ (X + 1)‖ + ‖ζ‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hζ, one_pow]; norm_num

lemma two_mul_mul_one_sub_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    2 * x * (1 - x) ≤ Real.sin (Real.pi * x) := by
  rcases le_total x (1 / 2) with h | h
  · have hj := Real.mul_le_sin (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos])
    have : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    nlinarith
  · have hj := Real.mul_le_sin (x := Real.pi * (1 - x)) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    have hs : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    have : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    nlinarith

lemma two_div_norm_sub_one_le {k : ℕ} (hk0 : 0 < k) (hkq : k < q) :
    0 < ‖stdAddChar (k : ZMod q) - 1‖ ∧
      2 / ‖stdAddChar (k : ZMod q) - 1‖ ≤ q / 2 * (1 / k + 1 / (q - k : ℝ)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hk0.trans hkq
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkq' : (k : ℝ) < q := by exact_mod_cast hkq
  set x : ℝ := k / q
  have hx0 : 0 < x := div_pos hkr hq
  have hx1 : x < 1 := (div_lt_one hq).2 hkq'
  have he : stdAddChar (k : ZMod q) = exp (I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    have := stdAddChar_coe (N := q) (k : ℤ)
    rw [Int.cast_natCast, Int.cast_natCast] at this
    rw [this]
    congr 1
    simp only [x]
    push_cast
    ring
  have hsin : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  have hn : ‖stdAddChar (k : ZMod q) - 1‖ = 2 * Real.sin (Real.pi * x) := by
    rw [he, norm_exp_I_mul_ofReal_sub_one,
      show 2 * Real.pi * x / 2 = Real.pi * x by ring, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine ⟨by rw [hn]; positivity, ?_⟩
  rw [hn]
  have hj := two_mul_mul_one_sub_le_sin hx0.le hx1.le
  have hqk : (0 : ℝ) < q - k := by linarith
  have hprod : 0 < 2 * x * (1 - x) := by
    have : 0 < 1 - x := by linarith
    positivity
  calc 2 / (2 * Real.sin (Real.pi * x)) = 1 / Real.sin (Real.pi * x) := by
        field_simp
    _ ≤ 1 / (2 * x * (1 - x)) := one_div_le_one_div_of_le hprod hj
    _ = q / 2 * (1 / k + 1 / (q - k : ℝ)) := by
        simp only [x]
        field_simp
        ring

lemma sum_Ioo_inv_le (q : ℕ) : ∑ k ∈ Ioo 0 q, (1 / (k : ℝ)) ≤ 1 + Real.log q := by
  have hsub : Ioo 0 q ⊆ Icc 1 q := fun k hk => by
    simp only [mem_Ioo] at hk
    simp only [mem_Icc]
    omega
  calc ∑ k ∈ Ioo 0 q, (1 / (k : ℝ)) ≤ ∑ k ∈ Icc 1 q, (1 / (k : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
    _ = (harmonic q : ℝ) := by
        simp [harmonic_eq_sum_Icc]
    _ ≤ 1 + Real.log q := harmonic_le_one_add_log q

lemma sum_two_div_norm_sub_one_le :
    ∑ b ∈ univ.erase (0 : ZMod q), 2 / ‖stdAddChar b - 1‖ ≤ q * (1 + Real.log q) := by
  -- Index the nonzero classes by `0 < k < q`.
  have hre : ∑ b ∈ univ.erase (0 : ZMod q), 2 / ‖stdAddChar b - 1‖ =
      ∑ k ∈ Ioo 0 q, 2 / ‖stdAddChar (k : ZMod q) - 1‖ := by
    refine sum_nbij' (fun b => b.val) (fun k => (k : ZMod q)) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [mem_erase, mem_univ, and_true] at hb
      simp only [mem_Ioo]
      exact ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero b).2 hb), ZMod.val_lt b⟩
    · intro k hk
      simp only [mem_Ioo] at hk
      simp only [mem_erase, mem_univ, and_true, ne_eq]
      intro h0
      have := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hk.2, ZMod.val_zero] at this
      omega
    · intro b _
      exact ZMod.natCast_zmod_val b
    · intro k hk
      simp only [mem_Ioo] at hk
      exact ZMod.val_natCast_of_lt hk.2
    · intro b _
      rw [ZMod.natCast_zmod_val]
  have hrefl : ∑ k ∈ Ioo 0 q, (1 / (q - k : ℝ)) = ∑ k ∈ Ioo 0 q, (1 / (k : ℝ)) := by
    refine sum_nbij' (fun k => q - k) (fun k => q - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Ioo] at hk ⊢; omega
    · intro k hk; simp only [mem_Ioo] at hk ⊢; omega
    · intro k hk; simp only [mem_Ioo] at hk; omega
    · intro k hk; simp only [mem_Ioo] at hk; omega
    · intro k hk
      simp only [mem_Ioo] at hk
      rw [Nat.cast_sub hk.2.le]
  rw [hre]
  calc ∑ k ∈ Ioo 0 q, 2 / ‖stdAddChar (k : ZMod q) - 1‖
      ≤ ∑ k ∈ Ioo 0 q, (q / 2 * (1 / k + 1 / (q - k : ℝ))) := by
        refine sum_le_sum fun k hk => ?_
        simp only [mem_Ioo] at hk
        exact (two_div_norm_sub_one_le hk.1 hk.2).2
    _ = q / 2 * (∑ k ∈ Ioo 0 q, (1 / (k : ℝ)) + ∑ k ∈ Ioo 0 q, (1 / (q - k : ℝ))) := by
        rw [← mul_sum, sum_add_distrib]
    _ = q * ∑ k ∈ Ioo 0 q, (1 / (k : ℝ)) := by
        rw [hrefl]
        ring
    _ ≤ q * (1 + Real.log q) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_le q) (Nat.cast_nonneg q)

theorem norm_sum_le_of_isPrimitive (hχ : χ.IsPrimitive) (hq : q ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ √q * (1 + Real.log q) := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set τ := gaussSum χ stdAddChar
  -- `q ∑ χ v = τ ∑ₐ χ⁻¹(a) ∑_v e(-a)^v`.
  have hpow (a : ZMod q) (v : ℕ) : stdAddChar (-(a * (v : ZMod q))) = stdAddChar (-a) ^ v := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    ring_nf
  have hsum : (q : ℂ) * ∑ v ∈ Ioc 0 X, χ v =
      τ * ∑ a : ZMod q, χ⁻¹ a * ∑ v ∈ Ioc 0 X, stdAddChar (-a) ^ v := by
    rw [mul_sum]
    simp_rw [mul_apply_eq hχ, hpow, mul_sum]
    rw [sum_comm]
  -- Only `a ≠ 0` contributes, each at most `2 / ‖e(-a) - 1‖`.
  have hterm (a : ZMod q) :
      ‖χ⁻¹ a * ∑ v ∈ Ioc 0 X, stdAddChar (-a) ^ v‖ ≤
        if a = 0 then 0 else 2 / ‖stdAddChar (-a) - 1‖ := by
    split_ifs with ha
    · rw [ha, MulChar.map_zero, zero_mul, norm_zero]
    · have hb : -a ≠ 0 := neg_ne_zero.2 ha
      have hk0 : 0 < (-a).val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).2 hb)
      have hne := (two_div_norm_sub_one_le hk0 (ZMod.val_lt (-a))).1
      rw [ZMod.natCast_zmod_val] at hne
      have h1 : stdAddChar (-a) ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hne; exact hne.false
      rw [norm_mul]
      calc ‖χ⁻¹ a‖ * ‖∑ v ∈ Ioc 0 X, stdAddChar (-a) ^ v‖
          ≤ 1 * (2 / ‖stdAddChar (-a) - 1‖) :=
            mul_le_mul ((χ⁻¹).norm_le_one a) (norm_sum_pow_le (AddChar.norm_apply _ _) h1 X)
              (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  have hneg : ∑ a : ZMod q, (if a = 0 then (0 : ℝ) else 2 / ‖stdAddChar (-a) - 1‖) =
      ∑ b ∈ univ.erase (0 : ZMod q), 2 / ‖stdAddChar b - 1‖ := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q)), ite_eq_left rfl, add_zero]
    refine sum_nbij' (fun a => -a) (fun b => -b) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simpa using ha
    · intro b hb; simpa using hb
    · intro a _; exact neg_neg a
    · intro b _; exact neg_neg b
    · intro a ha
      simp only [mem_erase, mem_univ, and_true] at ha
      rw [ite_eq_right ha]
  have hmain : (q : ℝ) * ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ √q * (q * (1 + Real.log q)) := by
    have : ‖(q : ℂ) * ∑ v ∈ Ioc 0 X, χ v‖ = q * ‖∑ v ∈ Ioc 0 X, χ v‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [← this, hsum, norm_mul, norm_gaussSum_of_isPrimitive hχ]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc ‖∑ a : ZMod q, χ⁻¹ a * ∑ v ∈ Ioc 0 X, stdAddChar (-a) ^ v‖
        ≤ ∑ a : ZMod q, ‖χ⁻¹ a * ∑ v ∈ Ioc 0 X, stdAddChar (-a) ^ v‖ := norm_sum_le _ _
      _ ≤ ∑ a : ZMod q, (if a = 0 then (0 : ℝ) else 2 / ‖stdAddChar (-a) - 1‖) :=
          sum_le_sum fun a _ => hterm a
      _ = _ := hneg
      _ ≤ q * (1 + Real.log q) := sum_two_div_norm_sub_one_le
  have : √q * (q * (1 + Real.log q)) = q * (√q * (1 + Real.log q)) := by ring
  rw [this] at hmain
  exact le_of_mul_le_mul_left hmain hq0

lemma card_divisors_le (n : ℕ) : (n.divisors.card : ℝ) ≤ 2 * √n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set A := n.divisors.filter (fun e => e * e ≤ n)
  set B := n.divisors.filter (fun e => ¬ e * e ≤ n)
  have hA : A.card ≤ Nat.sqrt n := by
    calc A.card ≤ (Icc 1 (Nat.sqrt n)).card := card_le_card fun e he => by
          simp only [A, mem_filter, Nat.mem_divisors] at he
          simp only [mem_Icc]
          exact ⟨Nat.pos_of_dvd_of_pos he.1.1 hn, Nat.le_sqrt.2 he.2⟩
      _ = Nat.sqrt n := by simp
  have hB : B.card ≤ A.card := by
    refine card_le_card_of_injOn (fun e => n / e) ?_ ?_
    · intro e he
      simp only [B, mem_coe, mem_filter, Nat.mem_divisors, not_le] at he
      simp only [A, mem_coe, mem_filter, Nat.mem_divisors]
      obtain ⟨⟨hd, hn0⟩, hlt⟩ := he
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos hd hn
      refine ⟨⟨Nat.div_dvd_of_dvd hd, hn0⟩, ?_⟩
      have h1 : n / e < e := (Nat.div_lt_iff_lt_mul he0).2 hlt
      calc n / e * (n / e) ≤ n / e * e := Nat.mul_le_mul_left _ h1.le
        _ = n := Nat.div_mul_cancel hd
    · intro e₁ he₁ e₂ he₂ h
      simp only [B, mem_coe, mem_filter, Nat.mem_divisors] at he₁ he₂
      simp only at h
      rw [← Nat.div_div_self he₁.1.1 he₁.1.2, h, Nat.div_div_self he₂.1.1 he₂.1.2]
  have hcard : n.divisors.card = A.card + B.card :=
    (card_filter_add_card_filter_not (fun e => e * e ≤ n)).symm
  have hs : (Nat.sqrt n : ℝ) ≤ √n := Real.nat_sqrt_le_real_sqrt
  calc (n.divisors.card : ℝ) = A.card + B.card := by exact_mod_cast hcard
    _ ≤ Nat.sqrt n + Nat.sqrt n := by
        have h1 : (A.card : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hA
        have h2 : (B.card : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hB.trans hA
        linarith
    _ ≤ 2 * √n := by linarith

lemma sum_moebius_filter_dvd (v : ℕ) :
    ∑ e ∈ q.divisors.filter (· ∣ v), (ArithmeticFunction.moebius e : ℂ) =
      if v.Coprime q then 1 else 0 := by
  have hq : q ≠ 0 := NeZero.ne q
  have hg : Nat.gcd v q ≠ 0 := Nat.gcd_ne_zero_right hq
  have hset : q.divisors.filter (· ∣ v) = (Nat.gcd v q).divisors := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [hset]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd v q))
    ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  simp only [Nat.coprime_iff_gcd_eq_one]
  exact_mod_cast h

lemma sum_filter_dvd_eq {e : ℕ} (he : 0 < e) (X : ℕ) (f : ℕ → ℂ) :
    ∑ v ∈ (Ioc 0 X).filter (e ∣ ·), f v = ∑ w ∈ Ioc 0 (X / e), f (e * w) := by
  refine sum_nbij' (fun v => v / e) (fun w => e * w) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_Ioc] at hv
    obtain ⟨⟨h0, hX⟩, hd⟩ := hv
    simp only [mem_Ioc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd h0 hd) he, Nat.div_le_div_right hX⟩
  · intro w hw
    simp only [mem_Ioc] at hw
    simp only [mem_filter, mem_Ioc]
    exact ⟨⟨Nat.mul_pos he hw.1, (Nat.le_div_iff_mul_le he).1 hw.2 |>.trans_eq' (mul_comm _ _)⟩,
      dvd_mul_right e w⟩
  · intro v hv
    simp only [mem_filter, mem_Ioc] at hv
    exact Nat.mul_div_cancel' hv.2
  · intro w _
    exact Nat.mul_div_cancel_left w he
  · intro v hv
    simp only [mem_filter, mem_Ioc] at hv
    rw [Nat.mul_div_cancel' hv.2]

theorem polya_vinogradov (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ 2 * √q * (1 + Real.log q) := by
  classical
  set c := χ.conductor
  have hcq : c ∣ q := χ.conductor_dvd_level
  have hq0 : q ≠ 0 := NeZero.ne q
  have hc0 : c ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ hcq))
  have : NeZero c := ⟨hc0⟩
  have hc1 : c ≠ 1 := fun h => hχ (eq_one_iff_conductor_eq_one.2 h)
  set χ' := χ.primitiveCharacter
  set B : ℝ := √c * (1 + Real.log c)
  have hB : 0 ≤ B := by
    have : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc0)
    positivity
  -- On `ℕ`, `χ v = χ' v` for `v` prime to `q` and `0` otherwise.
  have happ (v : ℕ) : χ v = χ' v * if v.Coprime q then 1 else 0 := by
    split_ifs with hv
    · rw [mul_one]
      have := primitiveCharacter_apply_of_isCoprime χ (Nat.isCoprime_iff_coprime.2 hv)
      rw [Int.cast_natCast, Int.cast_natCast] at this
      exact this.symm
    · rw [mul_zero]
      exact MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])
  -- Möbius inversion.
  have hexp : ∑ v ∈ Ioc 0 X, χ v = ∑ e ∈ q.divisors,
      (ArithmeticFunction.moebius e : ℂ) * (χ' e * ∑ w ∈ Ioc 0 (X / e), χ' w) := by
    have h1 : ∀ v ∈ Ioc 0 X, χ v = ∑ e ∈ q.divisors,
        if e ∣ v then (ArithmeticFunction.moebius e : ℂ) * χ' v else 0 := by
      intro v _
      rw [happ, ← sum_moebius_filter_dvd, sum_filter, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun e he => ?_
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    rw [← sum_filter, sum_filter_dvd_eq he0 X (fun v => (ArithmeticFunction.moebius e : ℂ) * χ' v),
      mul_sum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    push_cast
    rw [map_mul]
  -- Only the `e` prime to `c` contribute; they divide `q / c`.
  have hterm (e : ℕ) :
      ‖(ArithmeticFunction.moebius e : ℂ) * (χ' e * ∑ w ∈ Ioc 0 (X / e), χ' w)‖ ≤
        if e.Coprime c then B else 0 := by
    split_ifs with he
    · rw [norm_mul, norm_mul]
      have hmu : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hχe : ‖χ' (e : ZMod c)‖ ≤ 1 := χ'.norm_le_one _
      have hW := norm_sum_le_of_isPrimitive (primitiveCharacter_isPrimitive χ) hc1 (X / e)
      calc ‖(ArithmeticFunction.moebius e : ℂ)‖ * (‖χ' (e : ZMod c)‖ *
            ‖∑ w ∈ Ioc 0 (X / e), χ' w‖) ≤ 1 * (1 * B) := by
            gcongr
        _ = B := by ring
    · have : χ' (e : ZMod c) = 0 := MulChar.map_nonunit χ' (by rwa [ZMod.isUnit_iff_coprime])
      rw [this, zero_mul, mul_zero, norm_zero]
  have hcount : ((q.divisors.filter (·.Coprime c)).card : ℝ) ≤ 2 * √((q / c : ℕ) : ℝ) := by
    have hsub : q.divisors.filter (·.Coprime c) ⊆ (q / c).divisors := fun e he => by
      simp only [mem_filter, Nat.mem_divisors] at he
      have hqc : q / c ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hcq)
        (Nat.pos_of_ne_zero hc0)).ne'
      exact Nat.mem_divisors.2 ⟨Nat.dvd_div_of_mul_dvd (he.2.symm.mul_dvd_of_dvd_of_dvd hcq he.1.1), hqc⟩
    have h1 : ((q.divisors.filter (·.Coprime c)).card : ℝ) ≤ ((q / c).divisors.card : ℝ) := by
      exact_mod_cast card_le_card hsub
    exact h1.trans (card_divisors_le _)
  have hsqrt : √((q / c : ℕ) : ℝ) * √c = √q := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, Nat.div_mul_cancel hcq]
  have hlog : Real.log c ≤ Real.log q :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hc0)
      (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hcq)
  rw [hexp]
  calc ‖∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℂ) *
        (χ' e * ∑ w ∈ Ioc 0 (X / e), χ' w)‖
      ≤ ∑ e ∈ q.divisors, (if e.Coprime c then B else 0) :=
        (norm_sum_le _ _).trans (sum_le_sum fun e _ => hterm e)
    _ = (q.divisors.filter (·.Coprime c)).card * B := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 2 * √((q / c : ℕ) : ℝ) * B := mul_le_mul_of_nonneg_right hcount hB
    _ = 2 * √q * (1 + Real.log c) := by
        simp only [B]
        rw [← hsqrt]
        ring
    _ ≤ 2 * √q * (1 + Real.log q) := by
        gcongr

section Induced
variable {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N)

lemma exists_isPrimitive_changeLevel_eq :
    ∃ (M : ℕ) (hM : M ∣ N) (ψ : DirichletCharacter ℂ M),
      NeZero M ∧ IsPrimitive ψ ∧ changeLevel hM ψ = ξ :=
  ⟨ξ.conductor, ξ.conductor_dvd_level, ξ.primitiveCharacter, ⟨ξ.conductor_ne_zero⟩,
    ξ.primitiveCharacter_isPrimitive, ξ.changeLevel_primitiveCharacter⟩

omit [NeZero N] in
lemma prod_euler_factor_ne_zero {M : ℕ} {s : ℂ} (h_re : s.re ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 - ξ p * (p : ℂ) ^ (-s)) ≠ 0 := by
  refine prod_ne_zero_iff.2 fun p hp h0 => ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  have h1 : ξ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h0).symm
  have hn : ‖ξ (p : ZMod N)‖ * (p : ℝ) ^ (-s.re) = 1 := by
    have := congrArg norm h1
    rwa [norm_mul, norm_natCast_cpow_of_pos hp0, neg_re, norm_one] at this
  by_cases hu : IsUnit (p : ZMod N)
  · have hξ : ‖ξ (p : ZMod N)‖ = 1 := by
      have h := ξ.unit_norm_eq_one hu.unit
      rwa [IsUnit.unit_spec] at h
    rw [hξ, one_mul] at hn
    have hl := congrArg Real.log hn
    rw [Real.log_rpow (by linarith), Real.log_one] at hl
    have : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
    exact h_re (by simpa [this] using hl)
  · rw [MulChar.map_nonunit ξ hu, norm_zero, zero_mul] at hn
    exact zero_ne_one hn

end Induced
end
end AegisOmega.Twist
end

/- AegisTwistPairsV1 -/
section
noncomputable section
open Nat Finset Real Complex
open scoped NumberTheorySymbols
namespace AegisOmega.TwistBox
open AegisOmega.Twist
variable {b : ℕ}

lemma Jcongr {x y : ℤ} (h : (x : ZMod b) = (y : ZMod b)) :
    J(x | b) = J(y | b) := jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' x y b).mp h)

lemma odd_place (h : ¬IsSquare b) :
    ∃ p ∈ b.primeFactors, Odd (b.factorization p) := by
  by_contra! hbad
  apply h
  have hb : b ≠ 0 := fun e ↦ h (e.symm ▸ (show IsSquare (0 : ℕ) from ⟨0, by simp⟩))
  rw [prod_primeFactors_coe_pow_factorization hb]
  apply Finset.isSquare_prod
  intro p _
  obtain ⟨a, ha⟩ : Even (b.factorization p.val) :=
    hbad _ p.property
  exact ⟨p.val ^ a, by rw [ha, pow_add]⟩

lemma jacobi_witness (hb : Odd b) (h : ¬ IsSquare b) :
    ∃ x : ℕ, J(x | b) = -1 := by
  obtain ⟨p,hpb,ho⟩ := odd_place h
  have hp := prime_of_mem_primeFactors hpb
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := hb.ne_two_of_dvd_nat (dvd_of_mem_primeFactors hpb)
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder (coprime_ordCompl hp hb.pos.ne') a.val 1
  have hneg : J(x | p) = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx, ZMod.natCast_zmod_val]
    exact ha
  have hone : J(x | ordCompl[p] b) = 1 := by
    apply (Jcongr (x := x) (y := 1) _).trans (jacobiSym.one_left _)
    simp only [Int.cast_natCast, Int.cast_one]
    rw [← Nat.cast_one (R := ZMod (ordCompl[p] b))]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hy
  have hu : ordCompl[p] b ≠ 0 := (Nat.ordCompl_pos p hb.pos.ne').ne'
  refine ⟨x, ?_⟩
  calc
    J(x | b) = J(x | p ^ b.factorization p * ordCompl[p] b) := by
      rw [ordProj_mul_ordCompl_eq_self]
    _ = _ := by rw [jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) hu,
      jacobiSym.pow_right, hneg, ho.neg_one_pow, hone, mul_one]

def symbol (b : ℕ) [NeZero b] : DirichletCharacter ℂ b where
  toFun z := J(z.val | b)
  map_one' := by
    have h : J((1 : ZMod b).val | b) = J(1 | b) :=
      Jcongr (by simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one])
    rw [h, jacobiSym.one_left, Int.cast_one]
  map_mul' x y := by
    have h : J((x*y).val | b) = J((x.val:ℤ) * y.val | b) :=
      Jcongr (by simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul])
    rw [h, jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' x hx := by
    have h : ¬ x.val.Coprime b := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact hx
    have hz : J(x.val | b) = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr
      (by rw [Int.gcd_natCast_natCast]; exact h)
    rw [hz, Int.cast_zero]

lemma symbol_cast [NeZero b] (x : ℤ) : symbol b x = J(x | b) := by
  change (J((x : ZMod b).val | b) : ℂ) = _
  rw [Jcongr (y := x) (by simp only [Int.cast_natCast,ZMod.natCast_zmod_val])]

lemma symbol_ne_one [NeZero b] (hb : Odd b) (h : ¬ IsSquare b) : symbol b ≠ 1 := by
  obtain ⟨x,hx⟩ := jacobi_witness hb h
  have hv := symbol_cast (b := b) x
  rw [hx, Int.cast_neg, Int.cast_one] at hv
  intro he
  rw [he] at hv
  by_cases hu : IsUnit (((x:ℤ) : ZMod b))
  · rw [MulChar.one_apply hu] at hv; norm_num at hv
  · rw [MulChar.map_nonunit _ hu] at hv; norm_num at hv

lemma symbol_bound (x : ℤ) (b : ℕ) : ‖(J(x | b) : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy x b with h|h|h <;> simp [h]

lemma odd_sum (hb : Odd b) (h : ¬ IsSquare b) (X : ℕ) :
    ‖∑ d ∈ Ioc 0 X, (J(-d | b) : ℂ)‖ ≤ 2 * √b * (1 + Real.log b) := by
  let : NeZero b := ⟨hb.pos.ne'⟩
  have he (d : ℕ) : (J(-d | b) : ℂ) = symbol b (-1) * symbol b d := by
    rw [← symbol_cast, ← map_mul]
    simp
  simp_rw [he, ← Finset.mul_sum, norm_mul]
  apply le_trans _ (polya_vinogradov (symbol_ne_one hb h) X)
  exact mul_le_of_le_one_left (norm_nonneg _) ((symbol b).norm_le_one (-1))

lemma coprime_part_square {u v g : ℕ} (hu : u * g ≠ 0) (hv : v * g ≠ 0)
    (hc : u.Coprime v) (hs : IsSquare (u * g * (v * g))) : IsSquare u := by
  by_contra h
  obtain ⟨p,hp,ho⟩ := odd_place h
  have hvp : ¬p ∣ v := (prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hc.of_dvd_left (dvd_of_mem_primeFactors hp))
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp hs
  have he := congrArg (fun a : ℕ ↦ a.factorization p) hw
  rw [Nat.factorization_mul hu hv, Nat.factorization_mul (left_ne_zero_of_mul hu)
    (right_ne_zero_of_mul hu), Nat.factorization_mul (left_ne_zero_of_mul hv)
      (right_ne_zero_of_mul hv), Nat.factorization_pow] at he
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hvp] at he
  rw [odd_iff] at ho
  omega

lemma diagonal_form {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hs : IsSquare (ordCompl[2] (n*m))) :
    ∃ i k a b c : ℕ, n = 2^i * (b^2 * a) ∧ m = 2^k * (c^2 * a) := by
  have hu := ordCompl_pos 2 hn
  have hv := ordCompl_pos 2 hm
  obtain ⟨a,u,v,_,hc,he,hf⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_left (ordCompl[2] m) hu)
  rw [ordCompl_mul,he,hf] at hs
  rw [he] at hu
  rw [hf] at hv
  obtain ⟨b,rfl⟩ := (isSquare_iff_exists_sq u).mp (coprime_part_square hu.ne' hv.ne' hc hs)
  obtain ⟨c,rfl⟩ := (isSquare_iff_exists_sq v).mp
    (coprime_part_square hv.ne' hu.ne' hc.symm (by rw [mul_comm]; exact hs))
  refine ⟨n.factorization 2, m.factorization 2, a, b, c, ?_, ?_⟩
  · rw [← he, ordProj_mul_ordCompl_eq_self]
  · rw [← hf, ordProj_mul_ordCompl_eq_self]

set_option maxHeartbeats 800000 in
theorem diagonal_majorant {a : ℝ} (ha : 1 / 2 < a) :
    ∃ D : ℕ+ × ℕ+ → ℝ, Summable D ∧ (∀ p, 0 ≤ D p) ∧
      ∀ m n : ℕ+, IsSquare (ordCompl[2] (m * n : ℕ)) →
        (m * n : ℝ) ^ (-a) ≤ D (m,n) := by
  let z : ℕ → ℝ := fun n ↦ (n:ℝ) ^ (2 * -a)
  let r := (2:ℝ) ^ (-a)
  have hz : Summable (fun n ↦ ‖z n‖) :=
    (summable_nat_rpow.mpr (by linarith : 2 * -a < -1)).norm
  have hr : Summable (fun i : ℕ ↦ ‖r ^ i‖) :=
    (summable_geometric_of_lt_one (by dsimp [r]; positivity : 0 ≤ r)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).norm
  let f (x : (ℕ × ℕ) × ℕ × ℕ × ℕ) :=
    (r ^ x.1.1 * r ^ x.1.2) * (z x.2.1 * (z x.2.2.1 * z x.2.2.2))
  let ind (x : (ℕ × ℕ) × ℕ × ℕ × ℕ) :=
    ((2 ^ x.1.1 * (x.2.2.1 ^ 2 * x.2.1)).toPNat',
      (2 ^ x.1.2 * (x.2.2.2 ^ 2 * x.2.1)).toPNat')
  have hf : Summable f :=
    summable_mul_of_summable_norm (hr.mul_norm hr) (hz.mul_norm (hz.mul_norm hz))
  have hfn : ∀ x, 0 ≤ f x := by intro x; dsimp [f,z,r]; positivity
  refine ⟨_, (hf.hasSum.tsum_fiberwise ind).summable, fun p ↦ tsum_nonneg (fun _ ↦ hfn _), ?_⟩
  intro m n hs
  obtain ⟨i,k,b,u,v,he,hf'⟩ := diagonal_form m.ne_zero n.ne_zero hs
  have hind : ind ((i,k),b,u,v) = (m,n) := by simp [ind, ← he, ← hf']
  have hw (d : ℕ) : ((2:ℝ) ^ d) ^ (-a) = r ^ d := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  have hsq (d : ℕ) : ((d:ℝ) ^ 2) ^ (-a) = z d := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    simp [z]
  have hval : (m * n : ℝ) ^ (-a) = f ((i,k),b,u,v) := by
    rw [he,hf']
    push_cast
    have eq : 2 ^ i * ((u:ℝ) ^ 2 * b) * (2 ^ k * ((v:ℝ) ^ 2 * b)) =
        (2 ^ i * (2:ℝ) ^ k) * (b ^ 2 * (u ^ 2 * (v:ℝ) ^ 2)) := by ring
    rw [eq]
    dsimp only [f]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), hw, hw, Real.mul_rpow (by positivity) (by positivity), hsq,
      Real.mul_rpow (by positivity) (by positivity), hsq, hsq]
  rw [hval]
  exact (hf.subtype _).le_tsum ⟨((i,k),b,u,v), hind⟩ (fun _ _ ↦ hfn _)

lemma offdiag_power {a : ℝ} (ha : 0 < a) (hn : b ≠ 0)
    (h : ¬IsSquare (ordCompl[2] b)) (X : ℕ) :
    ‖∑ d ∈ Ioc 0 X, (J(-d | ordCompl[2] b) : ℂ)‖ ≤
      2 * (1 + a⁻¹) * (b : ℝ) ^ (1/2 + a) := by
  have hu : Odd (ordCompl[2] b) := Nat.coprime_two_left.mp (coprime_ordCompl prime_two hn)
  have h₁ : (1:ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h₂ : 1 + Real.log b ≤ (1 + a⁻¹) * (b:ℝ) ^ a := by
    rw [add_mul, one_mul, inv_mul_eq_div]
    exact add_le_add (Real.one_le_rpow h₁ ha.le) (Real.log_le_rpow_div (by positivity) ha)
  have hb : 1 ≤ ((ordCompl[2] b : ℕ) : ℝ) := by exact_mod_cast hu.pos
  have hp := Nat.ordCompl_le b 2
  calc
    _ ≤ 2 * √(ordCompl[2] b : ℕ) * (1 + Real.log (ordCompl[2] b : ℕ)) := odd_sum hu h X
    _ ≤ 2 * √b * (1 + Real.log b) := by
      have : 0 ≤ Real.log b := Real.log_nonneg h₁
      have hlog : 0 ≤ Real.log (ordCompl[2] b : ℕ) := Real.log_nonneg hb
      have hble : ((ordCompl[2] b : ℕ) : ℝ) ≤ b := by exact_mod_cast hp
      gcongr
    _ ≤ 2 * √b * ((1 + a⁻¹) * (b:ℝ) ^ a) := by gcongr
    _ = _ := by rw [Real.rpow_add (by linarith : 0 < (b : ℝ)), Real.sqrt_eq_rpow]; ring

end AegisOmega.TwistBox
end
end

/- AegisSievePVV1 -/
section
open Finset
open scoped NumberTheorySymbols
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {A : ℝ} {b m l p R X : ℕ} {f : ℕ → ℝ}

def dilationBound (f : ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ a X : ℕ, |∑ n ∈ Ioc 0 X, f (a*n)| ≤ A

lemma real_filter (hp : 0 < p) (X : ℕ) (g : ℕ → ℝ) :
    ∑ v ∈ (Ioc 0 X).filter (p ∣ ·), g v = ∑ w ∈ Ioc 0 (X / p), g (p * w) := by
  exact_mod_cast Twist.sum_filter_dvd_eq hp X (fun n => (g n:ℂ))

lemma pulse_bound (hp : p.Prime) (ha : 0 ≤ A) (hf : dilationBound f A) :
    dilationBound (fun n => pulse p n * f n) ((p:ℝ)^2 * A) := by
  intro a X
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht : 1 + (p:ℝ) ≤ (p:ℝ)^2 := by nlinarith
  have he : (∑ n ∈ Ioc 0 X, pulse p (a*n) * f (a*n)) =
      ∑ n ∈ Ioc 0 X, f (a*n) -
      (p:ℝ) * ∑ n ∈ (Ioc 0 X).filter (fun n => p ∣ a*n), f (a*n) := by
    rw [sum_filter,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun n _ => by unfold pulse; split <;> ring
  have he' : |∑ n ∈ (Ioc 0 X).filter (fun n => p ∣ a*n), f (a*n)| ≤ A := by
    by_cases hd : p ∣ a
    · simpa only [hp.dvd_mul,hd,true_or,filter_true] using
        (show |∑ n ∈ Ioc 0 X, f (a*n)| ≤ A from hf a X)
    · simp only [hp.dvd_mul, hd, false_or]
      rw [real_filter hp.pos X (fun n => f (a*n))]
      simpa only [mul_assoc] using hf (a*p) (X/p)
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  apply (add_le_add (hf a X) (mul_le_mul_of_nonneg_left he' (by positivity))).trans
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right ht ha

lemma product_bound (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (ha : 0 ≤ A) (hf : dilationBound f A) :
    dilationBound (fun n => (∏ p ∈ S, pulse p n) * f n) ((∏ p ∈ S, (p:ℝ))^2 * A) := by
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | @insert p S h ih =>
    have hi := ih (fun q hq => hp q (mem_insert_of_mem hq))
    have hj := pulse_bound (hp p (mem_insert_self p S)) (by positivity) hi
    simpa only [prod_insert h,mul_pow,mul_assoc] using hj

lemma unit_dilation (hm : Squarefree m) (ha : 0 ≤ A) (hf : dilationBound f A) :
    dilationBound (fun n => unitAtom m n * f n) ((m:ℝ)*A) := by
  have hi := product_bound m.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h) ha hf
  rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hm] at hi
  intro a X
  have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm.ne_zero
  simp only [unitAtom,mul_assoc,←mul_sum,abs_mul,abs_of_pos (inv_pos.mpr hm')]
  rw [inv_mul_le_iff₀ hm',←mul_assoc,←sq]
  exact hi a X

lemma pair_dilation (hm : Squarefree m) (hl : Squarefree l)
    (ha : 0 ≤ A) (hf : dilationBound f A) (hz : f 0 = 0) (X : ℕ) :
    |∑ n ∈ range (X+1), (unitAtom m n * unitAtom l n) * f n| ≤ (m:ℝ)*l*A := by
  have he := unit_dilation hm (by positivity) (unit_dilation hl ha hf) 1 X
  have hre : range (X+1) = insert 0 (Ioc 0 X) := by ext; simp
  rw [hre,sum_insert (by simp),hz,mul_zero,zero_add]
  simpa only [one_mul,mul_assoc] using he

theorem sieve_dilation (ha : 0 ≤ A) (hf : dilationBound f A) (hz : f 0 = 0)
    (R X : ℕ) :
    |∑ n ∈ range (X+1), (amp R n)^2 * f n| ≤ (R:ℝ)^4 * A := by
  rw [amp_expand]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _m ∈ sieveSet R, ∑ _l ∈ sieveSet R, (R:ℝ)^2 * A := by
      refine sum_le_sum fun m hm => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
      obtain ⟨_,h₁,h₂⟩ := sieve_entry hm
      obtain ⟨_,h₃,h₄⟩ := sieve_entry hl
      rw [sq]
      exact (pair_dilation h₂ h₄ ha hf hz X).trans (by gcongr)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      rw [← mul_assoc _ ((R:ℝ)^2),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (card_error _) ha

lemma jacobi_small (z : ℤ) (b : ℕ) : |(J(z | b):ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy z b with h|h|h <;> simp [h]

lemma pv_dilation (hb : Odd b) (hn : ¬ IsSquare b) :
    dilationBound (fun n => (J(-n | b):ℝ)) (2 * Real.sqrt b * (1 + Real.log b)) := by
  intro a X
  have hx : |∑ n ∈ Ioc 0 X, (J(-n | b):ℝ)| ≤ 2 * Real.sqrt b * (1 + Real.log b) := by
    rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sum]
    simpa only [Complex.ofReal_intCast] using TwistBox.odd_sum hb hn X
  have he (n : ℕ) : J(-(↑(a*n):ℤ) | b) = J(a | b) * J(-n | b) := by
    rw [Nat.cast_mul,←mul_neg,jacobiSym.mul_left]
  simp only [he,Int.cast_mul,←mul_sum,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (jacobi_small a b)).trans hx

end AegisOmega.KernelMean.Packet.Dyadic
end
end
