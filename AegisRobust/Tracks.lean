/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Supply

/-! Dirichlet polynomials and simultaneous readouts. -/

@[expose] public section

/- AegisSievePolynomialV1 -/
section
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic

lemma term_bound {c : ℕ → ℂ} {n : ℕ} {s : ℂ} {w σ : ℝ}
    (hn : 0 < n) (hc : ‖c n‖ ≤ w) (hs : σ ≤ s.re) :
    ‖seriesTerm c s n‖ ≤ w * (n:ℝ)^(-σ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [seriesTerm, norm_div, Complex.norm_natCast_cpow_of_pos hn,
    div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
  exact mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hn' (neg_le_neg hs))
    (by positivity) ((norm_nonneg _).trans hc)

theorem poly_diff {P : Finset ℕ} (c : ℕ → ℂ) (d : ℕ) (hp : ∀ n ∈ P, 0 < n) :
    Differentiable ℂ (twistPoly P c d) := by
  unfold twistPoly seriesTerm
  apply Differentiable.fun_sum
  intro n hn
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hp n hn).ne'
  have hd : Differentiable ℂ (fun s : ℂ => (n:ℂ)^s) :=
    differentiable_id.const_cpow (.inl hn')
  exact ((differentiable_const (c n)).fun_div hd
    (fun _ => Complex.cpow_ne_zero_iff.mpr (.inl hn'))).mul_const _

theorem poly_twist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (d : ℕ) [Fact d.Prime] (P : Finset ℕ) (s : ℂ) :
    twistPoly P (fun n : ℕ => χ (n : ZMod q)) d s =
      ∑ n ∈ P, (GqAnalytic.quadTwist χ d) n / (n:ℂ)^s := by
  apply Finset.sum_congr rfl
  intro n _
  rw [seriesTerm, symbol_z, Complex.ofReal_intCast, div_mul_eq_mul_div,
    GqAnalytic.quadTwist_apply]
  rfl

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveEnvelopeV1 -/
section
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open Finset

lemma oddCore_collision {m n : ℕ} (he : oddCore m = oddCore n) :
    IsSquare (ordCompl[2] (m * n)) := by
  rw [Nat.ordCompl_mul, core_eq, core_eq, he]
  exact ⟨coRoot m * coRoot n * oddCore n, by ring⟩

private lemma packet_row_le {ι : Type*} (P : Finset ℕ) (a : ι → ℕ → ℂ) (i : ι)
    (F : ℕ → ℕ → ℝ) (hF : ∀ m n, 0 ≤ F m n)
    (hpair : ∀ m ∈ P, ∀ n ∈ P, oddCore m = oddCore n → ‖a i m‖ * ‖a i n‖ ≤ F m n) :
    ∑ b ∈ labels P, ‖packets P a i b‖ ^ 2 ≤ ∑ m ∈ P, ∑ n ∈ P, F m n := by
  have hm : ∀ m ∈ P, oddCore m ∈ labels P := fun _ h => mem_image_of_mem oddCore h
  rw [← sum_fiberwise_of_maps_to hm (fun m => ∑ n ∈ P, F m n)]
  refine sum_le_sum fun b _ => ?_
  unfold packets
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  rw [sq, sum_mul_sum]
  refine sum_le_sum fun m hmb => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show P.filter (fun n => oddCore n = b) ⊆ P from filter_subset _ _) (fun n _ _ => hF m n))
  refine sum_le_sum fun n hnb => ?_
  obtain ⟨hmP, hm'⟩ := mem_filter.mp hmb
  obtain ⟨hnP, hn'⟩ := mem_filter.mp hnb
  exact hpair m hmP n hnP (hm'.trans hn'.symm)

private lemma sum_positive_pairs_le {P : Finset ℕ} (hp : ∀ n ∈ P, 0 < n)
    {D : ℕ+ × ℕ+ → ℝ} (hD : Summable D) (hpos : ∀ p, 0 ≤ D p) :
    ∑ m ∈ P, ∑ n ∈ P, D (m.toPNat', n.toPNat') ≤ ∑' p, D p := by
  have hinj : Set.InjOn Nat.toPNat' P := by
    intro m hm n hn he
    exact (PNat.toPNat'_coe (hp m hm)).symm.trans
      ((congrArg PNat.val he).trans (PNat.toPNat'_coe (hp n hn)))
  have h := hD.sum_le_tsum (P.image Nat.toPNat' ×ˢ P.image Nat.toPNat') (fun p _ => hpos p)
  simpa only [sum_product, sum_image hinj] using h

theorem packet_envelope {σ : ℝ} (hs : 1 / 2 < σ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ι : Type*) (I : Finset ι) (P : Finset ℕ)
      (a : ι → ℕ → ℂ) (w : ι → ℝ),
      (∀ n ∈ P, 0 < n) →
      (∀ i ∈ I, ∀ n ∈ P, ‖a i n‖ ≤ w i * (n : ℝ) ^ (-σ)) →
      packetMass I P a ≤ A * ∑ i ∈ I, w i ^ 2 := by
  obtain ⟨D, hD, hpos, hdiag⟩ := TwistBox.diagonal_majorant hs
  refine ⟨∑' p, D p, tsum_nonneg hpos, ?_⟩
  intro ι I P a w hp ha
  have hsum := sum_positive_pairs_le hp hD hpos
  rw [packetMass, trace, mul_sum]
  refine sum_le_sum fun i hi => ?_
  let F (m n : ℕ) := D (m.toPNat', n.toPNat') * w i ^ 2
  refine (packet_row_le P a i F (fun _ _ => mul_nonneg (hpos _) (sq_nonneg _)) ?_).trans ?_
  · intro m hm n hn he
    have hd := hdiag m.toPNat' n.toPNat'
    rw [PNat.toPNat'_coe (hp m hm), PNat.toPNat'_coe (hp n hn)] at hd
    have h₁ := ha i hi m hm
    have h₂ := ha i hi n hn
    calc
      _ ≤ w i * (m : ℝ) ^ (-σ) * (w i * (n : ℝ) ^ (-σ)) :=
        mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
      _ = ((m : ℝ) * n) ^ (-σ) * w i ^ 2 := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        ring
      _ ≤ F m n := mul_le_mul_of_nonneg_right (hd (oddCore_collision he)) (sq_nonneg _)
  · simpa only [F, sum_mul] using mul_le_mul_of_nonneg_right hsum (sq_nonneg (w i))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveShortV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {q U d : ℕ} [NeZero q] {s : ℂ} {R σ ε : ℝ}

lemma twL_prime (χ : DirichletCharacter ℂ q) (d : ℕ) [Fact d.Prime] :
    twL χ d = (quadTwist χ d).LFunction := by
  funext s
  exact dite_eq_left (Fact.out : d.Prime)

lemma twist_valid (χ : DirichletCharacter ℂ q) (hq : q ≤ U) (hd : d ∈ fullWindow ε U)
    [Fact d.Prime] : quadTwist χ d ≠ 1 := by
  obtain ⟨hh,_,hp,hr⟩ := in_full.mp hd
  exact quadTwist_ne_one d (by omega)
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (NeZero.pos q) (hq.trans_lt hh))).symm χ

lemma direct_eq (χ : DirichletCharacter ℂ q) (U d : ℕ) [Fact d.Prime] (s : ℂ) :
    direct χ U d s = ∑ n ∈ Ioc 0 U, LSeries.term (quadTwist χ d ·) s n := by
  unfold direct short
  rw [poly_twist]
  exact sum_congr rfl fun n hn => (LSeries.term_of_ne_zero (mem_Ioc.mp hn).1.ne' (fun m : ℕ => quadTwist χ d m) s).symm

omit [NeZero q] in
lemma inverse_eq (χ : DirichletCharacter ℂ q) (U d : ℕ) [Fact d.Prime] (s : ℂ) :
    inverseSum χ U d s = ∑ n ∈ Ioc 0 U, LSeries.term (mob (quadTwist χ d ·)) s n := by
  unfold inverseSum short twistPoly
  refine sum_congr rfl fun n hn => ?_
  rw [LSeries.term_of_ne_zero (mem_Ioc.mp hn).1.ne',seriesTerm,mob,mob,symbol_z,
    Complex.ofReal_intCast,quadTwist_apply,chiK]
  ring

def remainder (inv : Bool) (χ : DirichletCharacter ℂ q) (U d : ℕ) (s : ℂ) : ℂ :=
  if inv then 1 - twL χ d s * inverseSum χ U d s else twL χ d s - direct χ U d s

lemma short_diff (c : ℕ → ℂ) (U d : ℕ) : Differentiable ℂ (short c U d) :=
  poly_diff c d fun _ hn => (mem_Ioc.mp hn).1

lemma remainder_diff (inv : Bool) (χ : DirichletCharacter ℂ q)
    (hq : q ≤ U) (hd : d ∈ fullWindow ε U) : Differentiable ℂ (remainder inv χ U d) := by
  let _ : Fact d.Prime := ⟨(in_full.mp hd).2.2.1⟩
  have hf : Differentiable ℂ (twL χ d) := by
    rw [twL_prime]
    exact DirichletCharacter.differentiable_LFunction (twist_valid χ hq hd)
  cases inv
  · exact hf.sub (short_diff _ _ _)
  · exact (differentiable_const _).sub (hf.mul (short_diff _ _ _))

def zCost : ℝ := ∑' n : ℕ, (n:ℝ)^(-2:ℝ)

lemma zCost_nonneg : 0 ≤ zCost := tsum_nonneg fun n => by positivity

theorem series_tail {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (hu : 1 ≤ U) (hR : 2 ≤ R) (hs : s.re = R) :
    ‖LSeries c s - ∑ n ∈ Ioc 0 U, LSeries.term c s n‖ ≤ zCost * (U:ℝ)^(2-R) := by
  let z (n : ℕ) := (n:ℝ)^(-2:ℝ)
  have hz : Summable z := Real.summable_nat_rpow.mpr (by norm_num)
  have ha (n : ℕ) (hn : 0 < n) : ‖LSeries.term c s n‖ ≤ z n * (n:ℝ)^(2-R) := by
    rw [LSeries.term_of_ne_zero hn.ne']
    apply (term_bound hn (hc n) hs.ge).trans_eq
    unfold z
    rw [←Real.rpow_add (by positivity : (0:ℝ) < n),one_mul,show (-2:ℝ)+(2-R) = -R by ring]
  have hsm : Summable (LSeries.term c s) := by
    refine Summable.of_norm_bounded hz fun n => ?_
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [LSeries.term_zero,norm_zero]; unfold z; positivity
    exact (ha n hn).trans (mul_le_of_le_one_right (by unfold z; positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)))
  let I := Ioc 0 U
  let B : Set ℕ := (↑I)ᶜ
  have hpart (n : B) : ‖LSeries.term c s n‖ ≤ z n * (U:ℝ)^(2-R) := by
    rcases n.val.eq_zero_or_pos with hn|hn
    · rw [hn,LSeries.term_zero,norm_zero];unfold z;positivity
    have hnu : U < n.val := lt_of_not_ge fun h => n.property (mem_Ioc.mpr ⟨hn,h⟩)
    exact (ha _ hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity : (0:ℝ) < U)
        (Nat.cast_le.mpr hnu.le) (by linarith)) (by unfold z; positivity))
  rw [LSeries, ← hsm.sum_add_tsum_compl (s := I),add_sub_cancel_left]
  exact ((hsm.subtype (· ∈ B)).hasSum.norm_le_of_bounded
    ((hz.subtype (· ∈ B)).hasSum.mul_right _) hpart).trans
    (mul_le_mul_of_nonneg_right (hz.tsum_subtype_le z B (fun n => by unfold z; positivity))
      (by positivity))

def weighted (j : Fin 2) (inv : Bool) (χ : DirichletCharacter ℂ q) (U d : ℕ) (s : ℂ) : ℂ :=
  gaussianMellin j s * remainder inv χ U d s

lemma right_weighted (j : Fin 2) (inv : Bool) (χ : DirichletCharacter ℂ q) [Fact d.Prime]
    {A : ℝ} (hg : ‖gaussianMellin j s‖ ≤ A)
    (hu : 1 ≤ U) (hR : 2 ≤ R) (hs : s.re = R) :
    ‖weighted j inv χ U d s‖ ≤ (A + gammaCost R) * zCost * (U:ℝ)^(2-R) := by
  have hZ := zCost_nonneg
  have hA := (norm_nonneg _).trans hg
  have hG : 0 ≤ gammaCost R := abs_nonneg _
  have hs' : 1 < s.re := by linarith
  let ξ := quadTwist χ d
  have hb : ∀ n : ℕ, ‖ξ n‖ ≤ 1 := fun n => ξ.norm_le_one n
  rw [weighted,remainder,twL_prime]
  cases inv
  · rw [ite_eq_right (by decide : false ≠ true),direct_eq,DirichletCharacter.LFunction_eq_LSeries _ hs',
      norm_mul]
    apply (mul_le_mul (hg.trans (le_add_of_nonneg_right hG))
      (series_tail hb hu hR hs) (norm_nonneg _) (by positivity)).trans_eq
    ring
  · have hid : ξ.LFunction s * LSeries (mob (ξ ·)) s = 1 := by
      rw [ξ.LFunction_eq_LSeries hs']
      exact DirichletCharacter.LSeries.mul_mu_eq_one ξ hs'
    rw [ite_eq_left (rfl : true = true),inverse_eq,← show (quadTwist χ d).LFunction s *
      LSeries (mob (quadTwist χ d ·)) s = 1 from hid,← mul_sub,←mul_assoc,norm_mul]
    exact (mul_le_mul ((right_L (χ:=ξ) (j:=j) hR hs).trans (le_add_of_nonneg_left hA))
      (series_tail (norm_mul_moebius_le_one hb) hu hR hs) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)

theorem short_mean {σ : ℝ} (hs : 1/2 < σ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {U : ℕ} {D : Finset ℕ} {C : ℝ},
      0 ≤ C → RowMean U D C →
      ∀ (c : ℕ → ℂ) (s : ℂ) (w : ℝ),
      (∀ n ∈ Ioc 0 U, ‖seriesTerm c s n‖ ≤ w * (n:ℝ)^(-σ)) →
      ∑ d ∈ D, ‖short c U d s‖^2 ≤ D.card * (C * (A * w^2)) := by
  obtain ⟨A,hA,ha⟩ := packet_envelope.{0} hs
  refine ⟨A,hA,?_⟩
  intro U D C hC hh c s w h
  let a : Unit → ℕ → ℂ := fun _ => seriesTerm c s
  have hn : ∀ n ∈ Ioc 0 U, 0 < n := fun _ hn => (mem_Ioc.mp hn).1
  have hm := ha Unit {()} (Ioc 0 U) a (fun _ => w) hn (fun _ _ _ hn => h _ hn)
  rw [sum_singleton] at hm
  have he := hh {()} (Ioc 0 U) a (interval_packets fun _ hn => mem_Ioc.mp hn)
  simp only [rows,sum_singleton] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm hC) (Nat.cast_nonneg _))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveCriticalV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open DirichletCharacter
variable {q M U d : ℕ} [NeZero q] [NeZero M] {s : ℂ} {ε a L T : ℝ}

def eulerPrice (q : ℕ) : ℝ := 2 ^ (q.primeFactors.card + 1)

omit [NeZero M] in
lemma euler_price (ξ : DirichletCharacter ℂ M) (d : ℕ) [Fact d.Prime]
    (hs : 0 ≤ s.re) :
    ‖∏ p ∈ (q*d).primeFactors, (1 - ξ p * (p:ℂ)^(-s))‖ ≤ eulerPrice q := by
  have hc : (q*d).primeFactors.card ≤ q.primeFactors.card + 1 := by
    rw [Nat.primeFactors_mul (NeZero.ne q) (Fact.out : d.Prime).ne_zero,
      (Fact.out : d.Prime).primeFactors]
    exact (card_union_le _ _).trans (by simp)
  rw [norm_prod]
  calc
    _ ≤ ∏ _ ∈ (q*d).primeFactors, (2:ℝ) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      apply (norm_sub_le _ _).trans
      rw [norm_one,norm_mul,Complex.norm_natCast_cpow_of_pos hpr.pos,Complex.neg_re]
      have he := Real.rpow_le_one_of_one_le_of_nonpos
        (show (1:ℝ) ≤ p by exact_mod_cast hpr.pos) (neg_nonpos.mpr hs)
      exact (add_le_add (le_refl _) ((mul_le_of_le_one_right (norm_nonneg _) he).trans (ξ.norm_le_one _))).trans
        (by norm_num)
    _ ≤ _ := by
      rw [prod_const]
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc

lemma left_charge (ψ : DirichletCharacter ℂ M) (hψ : ψ.IsPrimitive)
    (hm : M ∣ q) (j : Fin 2) (hq : q ≤ U) (hd : d ∈ fullWindow ε U)
    [Fact d.Prime]
    (hj : quadTwist (ψ.changeLevel hm) d (-1) = (-1)^j.val)
    (ht : 0 < T) (hT : (q:ℝ) * d ≤ T^2) (hs : s.re = 2⁻¹) :
    ‖gaussianMellin j s * twL (ψ.changeLevel hm) d s‖ ^ 2 ≤
      (2*eulerPrice q)^2 * energy j (jac (ψ ·) d) T := by
  obtain ⟨hu,_,hp,hr⟩ := in_full.mp hd
  have h8 : d % 8 = 7 := by omega
  have h2 : d ≠ 2 := by omega
  have hcop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (NeZero.pos q) (hq.trans_lt hu))).symm.of_dvd_left hm
  have hn := quadTwist_ne_one d h2 hcop ψ
  have hl : quadTwist (ψ.changeLevel hm) d =
      changeLevel (Nat.mul_dvd_mul_right hm d) (quadTwist ψ d) := by
    simp [quadTwist, ← changeLevel_trans]
  have hj' : quadTwist ψ d (-1) = (-1)^j.val := by
    rw [hl] at hj
    have hh := Nat.mul_dvd_mul_right hm d
    have hx : changeLevel hh (quadTwist ψ d) (-1) = quadTwist ψ d (-1) := by
      simpa [ZMod.cast_neg_one,(ZMod.natCast_eq_zero_iff (q*d) (M*d)).mpr hh] using
        changeLevel_eq_cast_of_dvd (quadTwist ψ d) hh (-1)
    exact hx.symm.trans hj
  have hmt : ((M*d:ℕ):ℝ) ≤ T^2 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) hm)) (Nat.cast_nonneg _)).trans hT
  have hm0 := full_left hn hj' (primitive_twist ψ hψ hcop h2) ht hmt hs
  rw [twL_prime,hl,LFunction_changeLevel _ _ (.inl hn),← mul_assoc,norm_mul]
  have he := euler_price (q:=q) (quadTwist ψ d) d (s:=s) (by rw [hs];norm_num)
  apply (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hm0 he (norm_nonneg _) ((norm_nonneg _).trans hm0)) 2).trans
  rw [← energy_eq h8 ψ j T]
  have hadd : mass j (quadTwist ψ d ·) T ^ 2 ≤ energy j (quadTwist ψ d ·) T :=
    le_add_of_nonneg_right (sq_nonneg _)
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hadd (sq_nonneg (2*eulerPrice q)))

omit [NeZero q] in
lemma pay_mass {B : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hε : 0 < ε) (ha : 0 < a)
    (hu : 1 ≤ U)
    (hl : (U:ℝ)^(2+ε) ≤ (fullWindow ε U).card * (L * Real.log U))
    (ht : 0 < T) (hT : T^2 = (q:ℝ) * (U:ℝ)^(2+ε)) :
    B * T ^ (2 + 2 * (a / 2 / (2+ε))) ≤
      (fullWindow ε U).card *
        ((B * (q:ℝ)^(1+a/2/(2+ε)) * L / (a/2)) * (U:ℝ)^a) := by
  have h₁ : (1:ℝ) ≤ U := by exact_mod_cast hu
  have h₀ : (0:ℝ) < U := by linarith
  let e := a/2/(2+ε)
  have he : (2+ε)*(1+e) = (2+ε) + a/2 := by
    unfold e; field_simp
  have hlog := Real.log_le_rpow_div h₀.le (half_pos ha)
  have hpay := hl.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog hL) (Nat.cast_nonneg _))
  change B * T ^ (2+2*e) ≤ _
  rw [show 2+2*e = ((2:ℕ):ℝ)*(1+e) by push_cast;ring,
    Real.rpow_natCast_mul ht.le,hT,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul h₀.le, he,Real.rpow_add h₀,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpay
    (Real.rpow_nonneg h₀.le (a/2))) (by positivity : 0 ≤ B*(q:ℝ)^(1+e))).trans_eq
  rw [show (U:ℝ)^a = (U:ℝ)^(a/2)*(U:ℝ)^(a/2) by rw [←Real.rpow_add h₀,add_halves]]
  unfold e;ring

theorem critical_L (χ : DirichletCharacter ℂ q) (j : Fin 2)
    (hj : ∀ d : ℕ, ∀ [Fact d.Prime], d % 8 = 7 →
      quadTwist χ d (-1) = (-1)^j.val)
    (hL : 0 ≤ L) (he : 0 < ε) (ha : 0 < a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ U : ℕ, q ≤ U →
      (U:ℝ)^(2+ε) ≤ (fullWindow ε U).card * (L * Real.log U) →
      ∀ s : ℂ, s.re = 2⁻¹ →
        ∑ d ∈ fullWindow ε U, ‖gaussianMellin j s * twL χ d s‖^2 ≤
          (fullWindow ε U).card * (A * (U:ℝ)^a) := by
  obtain ⟨M,hm,ψ,hM,hψ,rfl⟩ := exists_isPrimitive_changeLevel_eq χ
  let e := a / 2 / (2+ε)
  obtain ⟨B,hB,hb⟩ := energy_mean (show 0 < e by unfold e;positivity)
  let C := (2*eulerPrice q)^2 * B
  have hc : 0 ≤ C := mul_nonneg (sq_nonneg _) hB
  refine ⟨C * (q:ℝ)^(1+e) * L / (a/2),by positivity,?_⟩
  intro U hq hl s hs
  have hu := (NeZero.one_le (n:=q)).trans hq
  let T := Real.sqrt ((q:ℝ) * (U:ℝ)^(2+ε))
  have ht : 0 < T := by
    have hq0 : 0 < q := NeZero.pos _
    have hu0 : 0 < U := hu
    unfold T; positivity
  have hT : T^2 = (q:ℝ) * (U:ℝ)^(2+ε) := Real.sq_sqrt (by positivity)
  have hsupp (d : ℕ) (hd : d ∈ fullWindow ε U) : (q:ℝ) * d ≤ T^2 := by
    rw [hT]
    exact mul_le_mul_of_nonneg_left (in_full.mp hd).2.1 (Nat.cast_nonneg _)
  have hsub : fullWindow ε U ⊆ Ioc 0 ⌊T^2⌋₊ := by
    intro d hd
    exact mem_Ioc.mpr ⟨(in_full.mp hd).2.2.1.pos,Nat.le_floor
      ((le_mul_of_one_le_left (Nat.cast_nonneg d)
        (by exact_mod_cast (NeZero.one_le (n:=q)) : (1:ℝ) ≤ q)).trans (hsupp d hd))⟩
  apply le_trans _ (pay_mass hc hL he ha hu hl ht hT)
  rw [show C = _ from (rfl : C = (2*eulerPrice q)^2 * B), mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hb j (ψ ·) (fun n => ψ.norm_le_one _) T ht) (sq_nonneg (2*eulerPrice q)))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
    mul_nonneg (sq_nonneg _) (energy_nonneg _ _ _))
  refine sum_le_sum fun d hd => ?_
  obtain ⟨_,_,hp,hr⟩ := in_full.mp hd
  let _ : Fact d.Prime := ⟨hp⟩
  exact left_charge ψ hψ hm j hq hd (hj d (by omega)) ht (hsupp d hd) hs

theorem critical_short {C : ℝ} (hC : 0 ≤ C) (ha : 0 < a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {D : Finset ℕ} {U : ℕ}, RowMean U D C →
      ∀ (c : ℕ → ℂ), (∀ n, ‖c n‖ ≤ 1) → ∀ s : ℂ, s.re = 2⁻¹ →
        ∑ d ∈ D, ‖short c U d s‖^2 ≤ D.card * (A * (U:ℝ)^a) := by
  obtain ⟨A,hA,h⟩ := short_mean (show (1:ℝ)/2 < 1/2 + a/2 by linarith)
  refine ⟨C*A,mul_nonneg hC hA,?_⟩
  intro D U hF c hc s hs
  have hbound (n : ℕ) (hn : n ∈ Ioc 0 U) :
      ‖seriesTerm c s n‖ ≤ (U:ℝ)^(a/2) * (n:ℝ)^(-(1/2+a/2)) := by
    have hp := (mem_Ioc.mp hn).1
    apply (term_bound hp (hc n) (show 1/2 ≤ s.re by rw [hs];norm_num)).trans
    rw [one_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (mem_Ioc.mp hn).2)
        (half_pos ha).le) (by positivity))
    rw [←Real.rpow_add (by positivity : (0:ℝ) < n),show a/2 + -(1/2+a/2) = -(1/2) by ring]
  apply (h hC hF c s _ hbound).trans_eq
  rw [←Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_assoc C]

lemma edge_norm (inv : Bool) (x y z g : ℂ) {G : ℝ} (hg : ‖g‖ ≤ G) :
    ‖g * (if inv then 1 - x*z else x-y)‖ ≤
      (G+1)^2 + ‖g * x‖^2 + ‖y‖^2 + ‖z‖^2 := by
  have hg' := (norm_nonneg _).trans hg
  cases inv
  · rw [ite_eq_right (by decide : false ≠ true),mul_sub]
    apply (norm_sub_le _ _).trans
    rw [norm_mul g y]
    nlinarith only [sq_nonneg (‖g*x‖-1),sq_nonneg (G-‖y‖),
      sq_nonneg ‖z‖,sq_nonneg ‖g*x‖,sq_nonneg (G+1),sq_nonneg ‖y‖,hg',
      mul_le_mul_of_nonneg_right hg (norm_nonneg y)]
  · rw [ite_eq_left (rfl : true = true),mul_sub,mul_one,←mul_assoc]
    apply (norm_sub_le _ _).trans
    rw [norm_mul (g*x)]
    nlinarith only [sq_nonneg (‖g*x‖-‖z‖),sq_nonneg G,sq_nonneg ‖y‖,sq_nonneg ‖z‖,
      sq_nonneg ‖g*x‖,hg,hg']

theorem critical_weighted (χ : DirichletCharacter ℂ q) (j : Fin 2)
    (hj : ∀ d : ℕ, ∀ [Fact d.Prime], d % 8 = 7 →
      quadTwist χ d (-1) = (-1)^j.val)
    {C : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (he : 0 < ε) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U : ℕ, q ≤ U →
      (U:ℝ)^(2+ε) ≤ (fullWindow ε U).card * (L * Real.log U) →
      RowMean U (fullWindow ε U) C →
      ∀ (inv : Bool) (s : ℂ), s.re = 2⁻¹ →
        ∑ d ∈ fullWindow ε U, ‖weighted j inv χ U d s‖ ≤
          (fullWindow ε U).card * (B * (U:ℝ)^a) := by
  obtain ⟨A,hA,h₁⟩ := critical_L χ j hj hL he ha
  obtain ⟨P,hP,h₂⟩ := critical_short hC ha
  obtain ⟨G,hG,h₃⟩ := gamma_strip_cap j (le_refl 2)
  refine ⟨(G+1)^2+A+P+P,by positivity,?_⟩
  intro U hq hl hh inv s hs
  have hu : (1:ℝ) ≤ U := by exact_mod_cast (NeZero.one_le (n:=q)).trans hq
  have hb := h₃ s ⟨hs.ge,by rw [hs];norm_num⟩
  have hc : ∀ n : ℕ, ‖χ n‖ ≤ 1 := fun n => χ.norm_le_one _
  apply (sum_le_sum (s:= fullWindow ε U) (fun d _ =>
    edge_norm inv (twL χ d s) (direct χ U d s) (inverseSum χ U d s)
      (gaussianMellin j s) hb)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  have h₀ := le_mul_of_one_le_right (sq_nonneg (G+1)) (Real.one_le_rpow hu ha.le)
  apply (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _)) (h₁ U hq hl s hs))
    (h₂ hh (χ ·) hc s hs)) (h₂ hh _ (norm_mul_moebius_le_one hc) s hs)).trans_eq
  ring

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveStripV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Complex.HadamardThreeLines
variable {q U d : ℕ} [NeZero q] {s : ℂ} {ε R : ℝ}

private def phaseAt (z : ℂ) : ℂ := (‖z‖:ℂ)/z

private lemma phase_le (z : ℂ) : ‖phaseAt z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz,phaseAt]
  rw [phaseAt,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

private lemma phase_value (z : ℂ) : phaseAt z * z = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  exact div_mul_cancel₀ _ hz

theorem l1_lines (D : Finset ℕ) (f : ℕ → ℂ → ℂ) {A B : ℝ}
    (hR : 2 ≤ R) (hs : s.re ∈ Set.Icc (2⁻¹:ℝ) R)
    (hd : ∀ d ∈ D, DifferentiableOn ℂ (f d) {z : ℂ | 0 < z.re})
    (hB : ∀ d ∈ D, ∃ b : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc (2⁻¹:ℝ) R → ‖f d z‖ ≤ b)
    (hl : ∀ z : ℂ, z.re = 2⁻¹ → ∑ d ∈ D, ‖f d z‖ ≤ A)
    (hr : ∀ z : ℂ, z.re = R → ∑ d ∈ D, ‖f d z‖ ≤ B) :
    ∑ d ∈ D, ‖f d s‖ ≤ A ^ (1 - (s.re-2⁻¹)/(R-2⁻¹)) * B ^ ((s.re-2⁻¹)/(R-2⁻¹)) := by
  let F := fun z => ∑ d ∈ D, phaseAt (f d s) * f d z
  have he : F s = (↑(∑ d ∈ D, ‖f d s‖) : ℂ) := by
    simp only [F,phase_value,Complex.ofReal_sum]
  have hf (z : ℂ) : ‖F z‖ ≤ ∑ d ∈ D, ‖f d z‖ := by
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun d _ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (phase_le _)
  have hcl : DiffContOnCl ℂ F (verticalStrip 2⁻¹ R) := by
    have h : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} :=
      DifferentiableOn.fun_sum (fun d hm => (hd d hm).const_mul _)
    apply DifferentiableOn.diffContOnCl
    rw [verticalStrip,Complex.closure_preimage_re,closure_Ioo (by linarith)]
    exact h.mono (fun _ hz => lt_of_lt_of_le (by norm_num : (0:ℝ) < 2⁻¹) hz.1)
  have hb : BddAbove (norm ∘ F '' verticalClosedStrip 2⁻¹ R) := by
    choose! b hb using hB
    exact ⟨∑ d ∈ D, b d, Set.forall_mem_image.mpr fun z hz =>
      (hf z).trans (sum_le_sum fun d hm => hb d hm z hz)⟩
  have hh := norm_le_interp_of_mem_verticalClosedStrip' (f:=F) (z:=s)
    (show (2⁻¹:ℝ) < R by linarith) hs hcl hb
    (fun z hz => (hf z).trans (hl z hz)) (fun z hz => (hf z).trans (hr z hz))
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hh
  exact hh

lemma short_coarse (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (U d : ℕ) [Fact d.Prime]
    (hs : 0 ≤ s.re) : ‖short c U d s‖ ≤ (U:ℝ) := by
  unfold short twistPoly
  have he : (U:ℝ) = ∑ _ ∈ Ioc 0 U, (1:ℝ) := by simp
  conv_rhs => rw [he]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun n hn => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_right (norm_nonneg _) (Dyadic.symbol_bound d n)).trans
  simpa using term_bound (mem_Ioc.mp hn).1 (hc n) hs

lemma strip_bdd (χ : DirichletCharacter ℂ q) (j : Fin 2)
    (inv : Bool) (hR : 2 ≤ R) (hq : q ≤ U)
    (hd : d ∈ fullWindow ε U) [Fact d.Prime]
    (hj : quadTwist χ d (-1) = (-1)^j.val) :
    ∃ b : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc (2⁻¹:ℝ) R → ‖weighted j inv χ U d z‖ ≤ b := by
  have hn := twist_valid χ hq hd
  obtain ⟨A,hA,ha⟩ := gamma_strip_cap j hR
  obtain ⟨B,hB,hb⟩ := strip_cap hR (fun _ ht => norm_gaussianTheta_char_le hn hj ht)
  have hc : ∀ n : ℕ, ‖χ n‖ ≤ 1 := fun n => χ.norm_le_one _
  refine ⟨(A+1)^2 + B^2 + (U:ℝ)^2 + (U:ℝ)^2,fun z hz => ?_⟩
  have hz' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2⁻¹) hz.1
  have hm : ‖gaussianMellin j z * twL χ d z‖ ≤ B := by
    rw [twL_prime,← mellin_gaussianTheta_char hn hj hz']
    exact hb z hz
  apply (edge_norm inv (twL χ d z) (direct χ U d z) (inverseSum χ U d z) _ (ha z hz)).trans
  exact add_le_add (add_le_add (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hm _))
    (pow_le_pow_left₀ (norm_nonneg _) (short_coarse _ hc U d hz'.le) _))
    (pow_le_pow_left₀ (norm_nonneg _) (short_coarse _ (norm_mul_moebius_le_one hc) U d hz'.le) _)

variable {α a σ b N C L : ℝ}

theorem choose_edges (hα : 0 < α) (hσ : α < σ - 1/2) (b : ℝ) :
    ∃ a R : ℝ, 0 < a ∧ 2 ≤ R ∧ b ≤ R ∧
      ∀ x : ℝ, σ ≤ x → x ≤ R →
        α + a * (1 - (x - 2⁻¹)/(R - 2⁻¹)) + (2-R)*((x - 2⁻¹)/(R - 2⁻¹)) ≤ 0 := by
  let a := (σ - 1/2 - α)/2
  have ha : 0 < a := by unfold a; linarith
  let R := max (max b 2) (2 * (σ-1/2) / a)
  have hr : 2 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨a,R,ha,hr,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro x hx _
  have hp : (0:ℝ) < R-2⁻¹ := by linarith
  have hbig := (div_le_iff₀ ha).mp (show 2 * (σ-1/2)/a ≤ R from le_max_right _ _)
  have hx' := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hr)
  have hy := mul_nonneg ha.le (show 0 ≤ x-2⁻¹ by linarith)
  have he : α+a = σ-1/2-a := by unfold a;ring
  let w := (x - 2⁻¹) / (R - 2⁻¹)
  have hmul : w * (R - 2⁻¹) = x - 2⁻¹ := div_mul_cancel₀ _ hp.ne'
  change α + a*(1-w)+(2-R)*w ≤ 0
  apply (mul_le_mul_iff_of_pos_right hp).mp
  rw [zero_mul,show (α + a*(1-w)+(2-R)*w) * (R-2⁻¹) =
    (α+a)*(R-2⁻¹) + (2-R-a)*(w*(R-2⁻¹)) by ring,hmul,he]
  linarith only [hx',hy,hbig,ha,he,hα]

lemma pay_edges (hU : (1:ℝ) ≤ U) (hN : 0 ≤ N) (hR : 2 ≤ R)
    (hs : s.re ∈ Set.Icc (2⁻¹:ℝ) R)
    (hp : α + a * (1 - (s.re - 2⁻¹)/(R - 2⁻¹)) +
      (2-R)*((s.re - 2⁻¹)/(R - 2⁻¹)) ≤ 0) :
    (U:ℝ)^α * ((N * (U:ℝ)^a)^(1-(s.re-2⁻¹)/(R-2⁻¹)) *
      (N * (U:ℝ)^(2-R))^((s.re-2⁻¹)/(R-2⁻¹))) ≤ N := by
  let w := (s.re-2⁻¹)/(R-2⁻¹)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hs.1) (by linarith)
  have hw' : 0 ≤ 1-w := sub_nonneg.mpr
    ((div_le_one (by linarith : 0 < R-2⁻¹)).mpr (by linarith [hs.2]))
  have hu : (0:ℝ) < U := by linarith
  rw [Real.mul_rpow hN (by positivity),Real.mul_rpow hN (by positivity),
    mul_mul_mul_comm (N ^ (1-w)) _ (N ^ w),← Real.rpow_add_of_nonneg hN hw' hw,
    sub_add_cancel,Real.rpow_one,←Real.rpow_mul hu.le,←Real.rpow_mul hu.le,
    mul_left_comm,←Real.rpow_add hu,←Real.rpow_add hu]
  apply mul_le_of_le_one_right hN
  apply Real.rpow_le_one_of_one_le_of_nonpos hU
  rw [←add_assoc]
  exact hp

theorem weighted_mean (χ : DirichletCharacter ℂ q) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (he : 0 < ε) (hα : 0 < α) (hσ : α < σ - 1/2) (b : ℝ) :
    ∃ (j : Fin 2) (A : ℝ), 0 ≤ A ∧
      ∀ U : ℕ, q ≤ U →
      (U:ℝ)^(2+ε) ≤ (fullWindow ε U).card * (L * Real.log U) →
      RowMean U (fullWindow ε U) C →
      ∀ (inv : Bool) (s : ℂ), σ ≤ s.re → s.re ≤ b →
        (U:ℝ)^α * ∑ d ∈ fullWindow ε U, ‖weighted j inv χ U d s‖ ≤
          (fullWindow ε U).card * A := by
  obtain ⟨j,hj⟩ := common_parity χ
  obtain ⟨a,R,ha,hR,hb,hw⟩ := choose_edges hα hσ b
  obtain ⟨A,hA,hl⟩ := critical_weighted χ j hj hC hL he ha
  obtain ⟨G,hG,hg⟩ := gamma_strip_cap j hR
  let B := (G+gammaCost R)*zCost
  have hB : 0 ≤ B := mul_nonneg (add_nonneg hG (abs_nonneg _)) zCost_nonneg
  refine ⟨j,A+B,add_nonneg hA hB,?_⟩
  intro U hq hlow hmean inv s hlo hup
  have hu : 1 ≤ U := (NeZero.one_le (n:=q)).trans hq
  let D := fullWindow ε U
  let N : ℝ := D.card * (A+B)
  have hs : s.re ∈ Set.Icc (2⁻¹:ℝ) R := ⟨by linarith,hup.trans hb⟩
  apply le_trans _ (pay_edges (by exact_mod_cast hu : (1:ℝ) ≤ U)
    (show 0 ≤ N by unfold N; positivity) hR hs (hw s.re hlo hs.2))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine l1_lines D (weighted j inv χ U) hR hs ?_ ?_ ?_ ?_
  · intro d hd
    exact gaussianMellin_differentiableOn_and_bdd.1.mul
      (remainder_diff inv χ hq hd).differentiableOn
  · intro d hd
    obtain ⟨_,_,hp,hr⟩ := in_full.mp hd
    let _ : Fact d.Prime := ⟨hp⟩
    exact strip_bdd χ j inv hR hq hd (hj d (by omega))
  · intro z hz
    apply (hl U hq hlow hmean inv z hz).trans
    unfold N D
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))
      (Nat.cast_nonneg _)
  · intro z hz
    have hgg := hg z ⟨by linarith,hz.le⟩
    unfold N
    rw [mul_assoc,←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun d hd => ?_
    let _ : Fact d.Prime := ⟨(in_full.mp hd).2.2.1⟩
    exact (right_weighted j inv χ hgg hu hR hz).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveDiskV1 -/
section
open Metric
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic

theorem disk_bound_two {F : ℂ → ℂ} (hf : Differentiable ℂ F) {z w : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : dist w z ≤ r/2) :
    ‖F w‖ ^ 2 ≤ 2 * Real.circleAverage (fun s => ‖F s‖ ^ 2) z r := by
  have hw' : w ∈ ball z |r| := by
    rw [mem_ball, abs_of_pos hr]
    linarith
  have hdist (s : ℂ) (hs : s ∈ sphere z |r|) : r/2 ≤ dist s w := by
    rw [mem_sphere, abs_of_pos hr] at hs
    linarith only [hs, hw, dist_triangle s w z]
  let g : ℂ → ℂ := fun s => ((s-z)/(s-w)) • (F s)^2
  have hf₂ : Differentiable ℂ (fun s => (F s)^2) := hf.pow 2
  have hmean : Real.circleAverage g z r = (F w)^2 :=
    hf₂.diffContOnCl.circleAverage_smul_div hw'
  have hg : ContinuousOn g (sphere z |r|) := by
    refine ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) ?_).smul hf₂.continuous.continuousOn
    intro s hs
    exact sub_ne_zero.mpr (dist_pos.mp ((half_pos hr).trans_le (hdist s hs)))
  calc
    ‖F w‖ ^ 2 = ‖Real.circleAverage g z r‖ := by rw [hmean, norm_pow]
    _ ≤ Real.circleAverage (fun s => ‖g s‖) z r :=
      Real.norm_circleAverage_le_circleAverage_norm
    _ ≤ Real.circleAverage (fun s => (2:ℝ) • ‖F s‖ ^ 2) z r := by
      have hc : Continuous (fun s => (2:ℝ) • ‖F s‖ ^ 2) :=
        (continuous_const (y := (2:ℝ))).smul (hf.continuous.norm.pow 2)
      refine Real.circleAverage_mono hg.norm.circleIntegrable'
        hc.continuousOn.circleIntegrable' ?_
      intro s hs
      have hsw := hdist s hs
      have hpos := (half_pos hr).trans_le hsw
      rw [mem_sphere, abs_of_pos hr] at hs
      unfold g
      rw [norm_smul, norm_div, norm_pow, smul_eq_mul, ← dist_eq_norm, ← dist_eq_norm, hs]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mpr (by linarith)) (sq_nonneg _)
    _ = _ := by rw [Real.circleAverage_fun_smul, smul_eq_mul]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveCompactV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Metric
variable {q U d : ℕ} [NeZero q] {K : Set ℂ} {s : ℂ} {ε R α : ℝ}

def expense (χ : DirichletCharacter ℂ q) (α : ℝ) (U d : ℕ) (z : ℂ) : ℝ :=
  ‖direct χ U d z‖^2 + ‖inverseSum χ U d z‖^2 +
  (U:ℝ)^α * (‖remainder false χ U d z‖ + ‖remainder true χ U d z‖)

lemma expense_nonneg (χ : DirichletCharacter ℂ q) (α : ℝ) (U d : ℕ) (z : ℂ) :
    0 ≤ expense χ α U d z := by unfold expense; positivity

lemma expense_cont (χ : DirichletCharacter ℂ q) (α : ℝ) (hq : q ≤ U)
    (hd : d ∈ fullWindow ε U) : Continuous (expense χ α U d) :=
  (((short_diff _ U d).continuous.norm.pow 2).add
    ((short_diff _ U d).continuous.norm.pow 2)).add
    (continuous_const.mul (((remainder_diff false χ hq hd).continuous.norm).add
      (remainder_diff true χ hq hd).continuous.norm))

lemma compact_edges (hK : IsCompact K) (hs : ∀ s ∈ K, α < s.re - 1/2) :
    ∃ σ b : ℝ, α < σ - 1/2 ∧ ∀ s ∈ K, s.re ∈ Set.Icc σ b := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨α+1,0,by linarith,fun _ h => h.elim⟩
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨w,_,hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.continuousOn
  exact ⟨z.re,w.re,hs z hz,fun s h =>
    ⟨isMinOn_iff.mp hmin s h,isMaxOn_iff.mp hmax s h⟩⟩

theorem expense_mean (χ : DirichletCharacter ℂ q) (he : 0 < ε)
    (hα : 0 < α) (hK : IsCompact K) (hs : ∀ s ∈ K, α < s.re - 1/2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ U : ℕ in atTop, ∀ s ∈ K,
      ∑ d ∈ fullWindow ε U, expense χ α U d s ≤ (fullWindow ε U).card * A := by
  obtain ⟨σ,b,hσ,hb⟩ := compact_edges hK hs
  obtain ⟨C,L,hC,hL,hW⟩ := full_mean he
  obtain ⟨j,B,hB,hwt⟩ := weighted_mean χ hC.le hL.le he hα hσ b
  obtain ⟨P,hP,hpoly⟩ := short_mean (show 1/2 < σ by linarith)
  obtain ⟨c,hc,hg⟩ := exists_pos_le_norm_gaussianMellin (j:=j) hK
    (fun z hz => by linarith [hs z hz])
  refine ⟨C*P+C*P+(B/c+B/c),by positivity,?_⟩
  filter_upwards [hW,eventually_ge_atTop q] with U hw hq
  intro s h
  let D := fullWindow ε U
  have hp (v : ℕ → ℂ) (hv : ∀ n, ‖v n‖ ≤ 1) :
      ∑ d ∈ D, ‖short v U d s‖^2 ≤ D.card * (C * P) := by
    have ht := hpoly hC.le hw.2.2 v s 1
      (fun n hn => term_bound (mem_Ioc.mp hn).1 (hv n) (hb s h).1)
    simpa only [one_pow,mul_one] using ht
  have herr (inv : Bool) :
      (U:ℝ)^α * ∑ d ∈ D, ‖remainder inv χ U d s‖ ≤ D.card * (B/c) := by
    have h₁ := hwt U hq hw.2.1 hw.2.2 inv s (hb s h).1 (hb s h).2
    simp only [weighted,norm_mul,← mul_sum] at h₁
    rw [← mul_div_assoc,le_div_iff₀ hc]
    rw [mul_right_comm, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hg s h) (by positivity)) (by positivity)) h₁
  have hχ : ∀ n : ℕ, ‖χ n‖ ≤ 1 := fun n => χ.norm_le_one _
  simp only [expense,sum_add_distrib,←mul_sum]
  rw [mul_add]
  exact (add_le_add (add_le_add (hp _ hχ) (hp _ (norm_mul_moebius_le_one hχ)))
    (add_le_add (herr false) (herr true))).trans_eq (by unfold D;ring)

lemma disk_l1 {F : ℂ → ℂ} (hf : Differentiable ℂ F) {z w : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : dist w z ≤ r/2) :
    ‖F w‖ ≤ 2 * Real.circleAverage (fun s => ‖F s‖) z r := by
  have hw' : w ∈ ball z |r| := by rw [mem_ball,abs_of_pos hr]; linarith
  have hdist (s : ℂ) (hs : s ∈ sphere z |r|) : r/2 ≤ dist s w := by
    rw [mem_sphere,abs_of_pos hr] at hs
    linarith only [hs,hw,dist_triangle s w z]
  let g : ℂ → ℂ := fun u => ((u-z)/(u-w)) • (F u)
  have hmean : Real.circleAverage g z r = F w := hf.diffContOnCl.circleAverage_smul_div hw'
  have hg : ContinuousOn g (sphere z |r|) := by
    refine ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) ?_).smul hf.continuous.continuousOn
    intro s hs
    exact sub_ne_zero.mpr (dist_pos.mp ((half_pos hr).trans_le (hdist s hs)))
  calc
    ‖F w‖ = ‖Real.circleAverage g z r‖ := by rw [hmean]
    _ ≤ Real.circleAverage (fun s => ‖g s‖) z r := Real.norm_circleAverage_le_circleAverage_norm
    _ ≤ Real.circleAverage (fun s => (2:ℝ) • ‖F s‖) z r := by
      have hh : Continuous (fun s => (2:ℝ) • ‖F s‖) :=
        (continuous_const (y:=(2:ℝ))).smul hf.continuous.norm
      refine Real.circleAverage_mono hg.norm.circleIntegrable' hh.continuousOn.circleIntegrable' ?_
      intro s hs
      have hsw := hdist s hs
      have hpos := (half_pos hr).trans_le hsw
      rw [mem_sphere,abs_of_pos hr] at hs
      unfold g
      rw [norm_smul,norm_div,smul_eq_mul,←dist_eq_norm,←dist_eq_norm,hs]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mpr (by linarith)) (norm_nonneg _)
    _ = _ := by rw [Real.circleAverage_fun_smul,smul_eq_mul]

lemma disk_expense (χ : DirichletCharacter ℂ q) (α : ℝ) (hq : q ≤ U)
    (hd : d ∈ fullWindow ε U) {z w : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : dist w z ≤ r/2) :
    expense χ α U d w ≤ 2 * Real.circleAverage (expense χ α U d) z r := by
  have hp : Differentiable ℂ (direct χ U d) := short_diff _ _ _
  have hm : Differentiable ℂ (inverseSum χ U d) := short_diff _ _ _
  have h₀ := remainder_diff false χ hq hd
  have h₁ := remainder_diff true χ hq hd
  let f := fun z => ‖direct χ U d z‖^2 + ‖inverseSum χ U d z‖^2
  let g := fun z => ‖remainder false χ U d z‖ + ‖remainder true χ U d z‖
  have hf : Continuous f := (hp.continuous.norm.pow 2).add (hm.continuous.norm.pow 2)
  have hg : Continuous g := h₀.continuous.norm.add h₁.continuous.norm
  have hsc : Continuous (fun z => ((U:ℝ)^α) • g z) := (continuous_const (y := (U:ℝ)^α)).smul hg
  change f w + (U:ℝ)^α * g w ≤ 2 * Real.circleAverage
    (fun z => f z + ((U:ℝ)^α) • g z) z r
  rw [Real.circleAverage_fun_add hf.continuousOn.circleIntegrable'
    hsc.continuousOn.circleIntegrable',Real.circleAverage_fun_smul,smul_eq_mul]
  unfold f g
  rw [Real.circleAverage_fun_add (f₁ := fun z => ‖direct χ U d z‖^2)
      (f₂ := fun z => ‖inverseSum χ U d z‖^2) ((hp.continuous.norm.pow 2).continuousOn.circleIntegrable')
      ((hm.continuous.norm.pow 2).continuousOn.circleIntegrable'),
    Real.circleAverage_fun_add h₀.continuous.norm.continuousOn.circleIntegrable'
      h₁.continuous.norm.continuousOn.circleIntegrable']
  exact (add_le_add (add_le_add (disk_bound_two hp hr hw) (disk_bound_two hm hr hw))
    (mul_le_mul_of_nonneg_left (add_le_add (disk_l1 h₀ hr hw) (disk_l1 h₁ hr hw))
      (show 0 ≤ (U:ℝ)^α by positivity))).trans_eq (by ring)

theorem compact_max (f : ℕ → ℕ → ℂ → ℝ)
    (hpos : ∀ U d z, 0 ≤ f U d z)
    (hreg : ∀ᶠ U : ℕ in atTop, ∀ d ∈ fullWindow ε U, Continuous (f U d) ∧
      ∀ z w : ℂ, ∀ {r : ℝ}, 0 < r → dist w z ≤ r/2 →
        f U d w ≤ 2 * Real.circleAverage (f U d) z r)
    (hpoint : ∀ {T : Set ℂ}, IsCompact T → (∀ s ∈ T, α < s.re - 1/2) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ U : ℕ in atTop, ∀ s ∈ T,
        ∑ d ∈ fullWindow ε U, f U d s ≤ (fullWindow ε U).card * A)
    (hK : IsCompact K) (hs : ∀ s ∈ K, α < s.re - 1/2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ U : ℕ in atTop, ∃ cost : ℕ → ℝ,
      (∑ d ∈ fullWindow ε U, cost d ≤ (fullWindow ε U).card * B) ∧
      ∀ d ∈ fullWindow ε U, 0 ≤ cost d ∧ ∀ s ∈ K, f U d s ≤ cost d := by
  classical
  have ho : IsOpen {s : ℂ | α < s.re - 1/2} :=
    isOpen_lt continuous_const (Complex.continuous_re.sub continuous_const)
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open ho (fun s h => hs s h)
  obtain ⟨A,hA,hmean⟩ := hpoint (hK.cthickening (r:=r)) (fun _ h => hsub h)
  obtain ⟨T,hT,ht,hcover⟩ := hK.finite_cover_balls (half_pos hr)
  let Z := ht.toFinset
  refine ⟨Z.card * (2 * A),by positivity,?_⟩
  filter_upwards [hmean,hreg] with U hU hq
  let D := fullWindow ε U
  let F := f U
  let b := fun (z : ℂ) d => 2 * Real.circleAverage (F d) z r
  have hb (z : ℂ) (d : ℕ) : 0 ≤ b z d :=
    mul_nonneg zero_le_two (Real.circleAverage_nonneg_of_nonneg (fun _ _ => hpos _ _ _))
  have hz (z : ℂ) (h : z ∈ Z) : z ∈ K := hT (ht.mem_toFinset.mp h)
  have hsum (z : ℂ) (hm : z ∈ Z) :
      ∑ d ∈ D, b z d ≤ 2 * (D.card * A) := by
    have hc : ∀ d ∈ D, Continuous (F d) := fun d h => (hq d h).1
    have hg : Continuous (fun s => ∑ d ∈ D, F d s) := continuous_finsetSum _ hc
    unfold b
    rw [← mul_sum,← Real.circleAverage_fun_sum (f:=F)
      (fun d hd => (hc d hd).continuousOn.circleIntegrable')]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    apply Real.circleAverage_mono_on_of_le_circle hg.continuousOn.circleIntegrable'
    intro s h
    rw [abs_of_pos hr] at h
    exact hU s (closedBall_subset_cthickening (hz z hm) r (sphere_subset_closedBall h))
  refine ⟨fun d => ∑ z ∈ Z, b z d,?_,?_⟩
  · rw [sum_comm]
    apply (sum_le_sum hsum).trans_eq
    rw [sum_const,nsmul_eq_mul]
    unfold D;ring
  · intro d hd
    refine ⟨sum_nonneg (fun _ _ => hb _ _),?_⟩
    intro s hs'
    obtain ⟨z,hz',hw⟩ := Set.mem_iUnion₂.mp (hcover hs')
    exact ((hq d hd).2 _ _ hr (mem_ball.mp hw).le).trans
      (single_le_sum (f:=fun z => b z d) (fun _ _ => hb _ _) (ht.mem_toFinset.mpr hz'))

theorem compact_mean (χ : DirichletCharacter ℂ q) (he : 0 < ε)
    (hα : 0 < α) (hK : IsCompact K) (hs : ∀ s ∈ K, α < s.re - 1/2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ U : ℕ in atTop, ∃ cost : ℕ → ℝ,
      (∑ d ∈ fullWindow ε U, cost d ≤ (fullWindow ε U).card * B) ∧
      ∀ d ∈ fullWindow ε U, 0 ≤ cost d ∧ ∀ s ∈ K, expense χ α U d s ≤ cost d := by
  refine compact_max (expense χ α) (expense_nonneg χ α) ?_ (expense_mean χ he hα) hK hs
  filter_upwards [eventually_ge_atTop q] with U hq
  exact fun d hd => ⟨expense_cont χ α hq hd,fun _ _ => disk_expense χ α hq hd⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveMangoldtV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open ArithmeticFunction
open scoped LSeries.notation
variable {q U d : ℕ} [NeZero q] {s : ℂ} {ε R α : ℝ}

def dirTerm (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) : ℂ :=
  χ n / (n:ℂ)^s

omit [NeZero q] in
lemma dirTerm_mul (χ : DirichletCharacter ℂ q) (s : ℂ) (m n : ℕ) :
    dirTerm χ s (m*n) = dirTerm χ s m * dirTerm χ s n := by
  rw [dirTerm,dirTerm,dirTerm,Nat.cast_mul,Nat.cast_mul,map_mul,
    Complex.natCast_mul_cpow,div_mul_div_comm]

omit [NeZero q] in
lemma dirTerm_deriv (χ : DirichletCharacter ℂ q) (s : ℂ) {n : ℕ} (hn : 0 < n) :
    HasDerivAt (fun z => dirTerm χ z n) (-(dirTerm χ s n * Real.log (n:ℝ))) s := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h₁ := ((hasDerivAt_id' s).neg.const_cpow (c:=(n:ℂ)) (.inl h)).const_mul (χ n)
  simp only [Pi.neg_apply,Complex.cpow_neg,mul_neg,mul_one] at h₁
  unfold dirTerm
  rw [Complex.ofReal_log (by positivity),Complex.ofReal_natCast]
  simp only [div_eq_mul_inv,←mul_assoc] at h₁ ⊢
  exact h₁

def logPoly (χ : DirichletCharacter ℂ q) (U d : ℕ) : ℂ → ℂ :=
  weightedShort χ (fun n => Real.log (n:ℝ)) U d

def spill (χ : DirichletCharacter ℂ q) (U d : ℕ) (s : ℂ) : ℂ :=
  direct χ U d s * primePoly χ U d s - logPoly χ U d s

omit [NeZero q] in
lemma weightedShort_eq (χ : DirichletCharacter ℂ q) (w : ℕ → ℝ) (U d : ℕ)
    [Fact d.Prime] (s : ℂ) :
    weightedShort χ w U d s = ∑ n ∈ Ioc 0 U, dirTerm (quadTwist χ d) s n * w n := by
  unfold weightedShort short twistPoly
  refine sum_congr rfl fun n _ => ?_
  rw [seriesTerm,dirTerm,symbol_z,Complex.ofReal_intCast,quadTwist_apply,chiK]
  ring

lemma direct_eq_dirTerm (χ : DirichletCharacter ℂ q) (U d : ℕ)
    [Fact d.Prime] (s : ℂ) :
    direct χ U d s = ∑ n ∈ Ioc 0 U, dirTerm (quadTwist χ d) s n := by
  rw [direct_eq]
  exact sum_congr rfl fun n hn => LSeries.term_of_ne_zero (mem_Ioc.mp hn).1.ne' _ _

theorem direct_deriv (χ : DirichletCharacter ℂ q) (U d : ℕ)
    [Fact d.Prime] (s : ℂ) :
    deriv (direct χ U d) s = -logPoly χ U d s := by
  rw [show direct χ U d = fun z => ∑ n ∈ Ioc 0 U, dirTerm (quadTwist χ d) z n
        from funext (direct_eq_dirTerm χ U d),logPoly,weightedShort_eq,←sum_neg_distrib]
  exact (HasDerivAt.fun_sum (A:=fun n z => dirTerm (quadTwist χ d) z n)
    (fun n hn => dirTerm_deriv _ s (mem_Ioc.mp hn).1)).deriv

def beyond (U : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 U) ×ˢ (Ioc 0 U)).filter (fun p => U < p.1 * p.2)

lemma mul_fibre {k : ℕ} (hk : k ∈ Ioc 0 U) :
    (((Ioc 0 U) ×ˢ (Ioc 0 U)).filter (fun p => p.1*p.2 ≤ U)).filter
      (fun p => p.1*p.2 = k) = k.divisorsAntidiagonal := by
  obtain ⟨hk,hku⟩ := mem_Ioc.mp hk
  ext ⟨m,n⟩
  simp only [mem_filter,mem_product,mem_Ioc,Nat.mem_divisorsAntidiagonal]
  constructor
  · exact fun h => ⟨h.2,hk.ne'⟩
  rintro ⟨rfl,_⟩
  have hm := Nat.pos_of_mul_pos_right hk
  have hn := Nat.pos_of_mul_pos_left hk
  exact ⟨⟨⟨⟨hm,(Nat.le_mul_of_pos_right _ hn).trans hku⟩,
    ⟨hn,(Nat.le_mul_of_pos_left _ hm).trans hku⟩⟩,hku⟩,rfl⟩

theorem spill_exact (χ : DirichletCharacter ℂ q) (U d : ℕ)
    [Fact d.Prime] (s : ℂ) :
    spill χ U d s = ∑ p ∈ beyond U,
      dirTerm (quadTwist χ d) s (p.1*p.2) * (Λ p.2 : ℂ) := by
  let ξ := quadTwist χ d
  let h := dirTerm ξ s
  let T := (Ioc 0 U) ×ˢ (Ioc 0 U)
  let g := fun p : ℕ × ℕ => p.1*p.2
  let X := T.filter (fun p => g p ≤ U)
  let f := fun p : ℕ × ℕ => h (g p) * (Λ p.2 : ℂ)
  have hm : ∀ p ∈ X, g p ∈ Ioc 0 U := by
    intro p hp
    obtain ⟨ht,hg⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    exact mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1,hg⟩
  have hlo : ∑ p ∈ X, f p = logPoly χ U d s := by
    rw [← sum_fiberwise_of_maps_to hm,logPoly,weightedShort_eq]
    refine sum_congr rfl fun k hk => ?_
    rw [show X.filter (fun p => g p = k) = k.divisorsAntidiagonal from mul_fibre hk]
    calc
      _ = ∑ p ∈ k.divisorsAntidiagonal, h k * (Λ p.2 : ℂ) := by
        apply sum_congr rfl
        intro p hp
        rw [show f p = h (p.1*p.2) * (Λ p.2 : ℂ) from rfl,
          (Nat.mem_divisorsAntidiagonal.mp hp).1]
      _ = _ := by
        rw [Nat.sum_divisorsAntidiagonal' (fun _ n => h k * (Λ n : ℂ)),← mul_sum,
          ← Complex.ofReal_sum,vonMangoldt_sum]
  have hprod : ∑ p ∈ T, f p = direct χ U d s * primePoly χ U d s := by
    rw [sum_product,direct_eq_dirTerm,primePoly,weightedShort_eq,sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    change dirTerm ξ s (m*n) * _ = _ * (_ * _)
    rw [dirTerm_mul,mul_assoc]
  have hsplit := sum_filter_add_sum_filter_not T (fun p => g p ≤ U) f
  simp only [not_le] at hsplit
  rw [spill,← hprod,← hsplit,← hlo,add_sub_cancel_left]
  rfl

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveSpillV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open ArithmeticFunction
open scoped LSeries.notation
variable {q U d : ℕ} [NeZero q] {s : ℂ} {ε R α : ℝ}
variable {a C σ : ℝ}

def zHalf : ℝ := ∑' n : ℕ, (n:ℝ)^(-(3/2):ℝ)

lemma zHalf_summable : Summable (fun n : ℕ => (n:ℝ)^(-(3/2):ℝ)) :=
  Real.summable_nat_rpow.mpr (by norm_num)

lemma zHalf_nonneg : 0 ≤ zHalf := tsum_nonneg (fun _ => by positivity)

omit [NeZero q] in
lemma pair_price (χ : DirichletCharacter ℂ q) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hu : 1 ≤ U) (hmn : U < m*n) (hR : 2 ≤ R) (hs : s.re = R) :
    ‖dirTerm χ s (m*n) * (Λ n : ℂ)‖ ≤
      ((m:ℝ)^(-(3/2):ℝ) * (n:ℝ)^(-(3/2):ℝ)) * (2*(U:ℝ)^(2-R)) := by
  have hp : 0 < m*n := Nat.mul_pos hm hn
  have ho : (0:ℝ) < (m*n : ℕ) := by positivity
  have hl : Λ n ≤ 2*((m*n:ℕ):ℝ)^(1/2:ℝ) := by
    apply vonMangoldt_le_log.trans
    apply (Real.log_le_log (by positivity : (0:ℝ) < n)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left n hm))).trans
    exact (Real.log_le_rpow_div ho.le (by norm_num : (0:ℝ) < 1/2)).trans_eq (by ring)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
  have ht : ‖dirTerm χ s (m*n)‖ ≤ ((m*n:ℕ):ℝ)^(-R) := by
    simpa only [one_mul,seriesTerm,dirTerm] using term_bound (c:=fun i => χ i) hp (χ.norm_le_one _) hs.ge
  apply (mul_le_mul ht hl vonMangoldt_nonneg (by positivity)).trans
  have hx := Real.rpow_le_rpow_of_nonpos (by positivity : (0:ℝ) < U)
    (Nat.cast_le.mpr hmn.le) (by linarith : 2-R ≤ 0)
  have hpow : (m:ℝ)^(-(3/2):ℝ) * (n:ℝ)^(-(3/2):ℝ) = ((m*n:ℕ):ℝ)^(-(3/2):ℝ) := by
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  rw [hpow]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx zero_le_two) (by positivity))
  rw [mul_left_comm,←Real.rpow_add ho,mul_left_comm _ (2:ℝ),←Real.rpow_add ho]
  rw [show -R+(1/2:ℝ) = -(3/2)+(2-R) by ring]

theorem spill_right (χ : DirichletCharacter ℂ q) [Fact d.Prime]
    (hu : 1 ≤ U) (hR : 2 ≤ R) (hs : s.re = R) :
    ‖spill χ U d s‖ ≤ 2*zHalf^2*(U:ℝ)^(2-R) := by
  let z := fun n : ℕ => (n:ℝ)^(-(3/2):ℝ)
  let I := Ioc 0 U
  let F := fun p : ℕ × ℕ => z p.1*z p.2 * (2*(U:ℝ)^(2-R))
  rw [spill_exact]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ p ∈ beyond U, F p)
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨ht,hgt⟩ := mem_filter.mp hp
    obtain ⟨hm,hn⟩ := mem_product.mp ht
    exact pair_price _ (mem_Ioc.mp hm).1 (mem_Ioc.mp hn).1 hu hgt hR hs
  have hz (n : ℕ) : 0 ≤ z n := by unfold z; positivity
  have ht : ∑ n ∈ I, z n ≤ zHalf := zHalf_summable.sum_le_tsum I (fun n _ => hz n)
  apply (sum_le_sum_of_subset_of_nonneg (show beyond U ⊆ I ×ˢ I from filter_subset _ _)
    (fun p _ _ => show 0 ≤ F p by unfold F z; positivity)).trans
  unfold F
  rw [← sum_mul,sum_product]
  simp only [←mul_sum,←sum_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul ht ht (sum_nonneg fun n _ => hz n) zHalf_nonneg)
    (show 0 ≤ 2*(U:ℝ)^(2-R) by positivity)).trans_eq (by ring)

def logSmall (c : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → ‖c n‖ ≤ Real.log (n:ℝ)

omit [NeZero q] in
lemma logSmall_mk (χ : DirichletCharacter ℂ q) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (h : ∀ n : ℕ, 0 < n → w n ≤ Real.log (n:ℝ)) :
    logSmall (fun n => χ n * (w n : ℂ)) := by
  intro n hn
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw n)]
  exact (mul_le_of_le_one_left (hw n) (χ.norm_le_one _)).trans (h n hn)

omit [NeZero q] in
lemma logSmall_prime (χ : DirichletCharacter ℂ q) :
    logSmall (fun n => χ n * (Λ n : ℂ)) :=
  logSmall_mk _ _ (fun _ => vonMangoldt_nonneg) (fun _ _ => vonMangoldt_le_log)

omit [NeZero q] in
lemma logSmall_log (χ : DirichletCharacter ℂ q) :
    logSmall (fun n => χ n * (Real.log (n:ℝ) : ℂ)) := by
  apply logSmall_mk _ (fun n => Real.log (n:ℝ)) _ (fun _ _ => le_rfl)
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  exact Real.log_nonneg (by exact_mod_cast hn)

theorem log_mean (hC : 0 ≤ C) (ha : 0 < a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {D : Finset ℕ} {U : ℕ}, RowMean U D C →
      ∀ (c : ℕ → ℂ), logSmall c → ∀ s : ℂ, s.re = 2⁻¹ →
        ∑ d ∈ D, ‖short c U d s‖^2 ≤ D.card * (A * (U:ℝ)^a) := by
  obtain ⟨A,hA,h⟩ := short_mean (show (1:ℝ)/2 < 1/2 + a/4 by linarith)
  refine ⟨C*A*(a/4)⁻¹^2,by positivity,?_⟩
  intro D U hF c hc s hs
  have hbound (n : ℕ) (hn : n ∈ Ioc 0 U) :
      ‖seriesTerm c s n‖ ≤ ((a/4)⁻¹*(U:ℝ)^(a/2)) * (n:ℝ)^(-(1/2+a/4)) := by
    have hp := (mem_Ioc.mp hn).1
    have hc' := (hc n hp).trans (Real.log_le_rpow_div (Nat.cast_nonneg _) (by linarith : 0<a/4))
    apply (term_bound hp hc' (show 1/2 ≤ s.re by rw [hs];norm_num)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (mem_Ioc.mp hn).2)
        (half_pos ha).le) (by positivity : 0 ≤ (a/4)⁻¹)) (by positivity))
    rw [div_eq_inv_mul,mul_assoc,mul_assoc,←Real.rpow_add (by positivity : (0:ℝ) < n),
      ←Real.rpow_add (by positivity : (0:ℝ) < n),show a/4 + -(1/2) = a/2 + -(1/2+a/4) by ring]
  apply (h hC hF c s _ hbound).trans_eq
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  ring

omit [NeZero q] in
lemma spill_diff (χ : DirichletCharacter ℂ q) (U d : ℕ) :
    Differentiable ℂ (spill χ U d) :=
  ((short_diff _ _ _).mul (short_diff _ _ _)).sub (short_diff _ _ _)

lemma spill_cap (χ : DirichletCharacter ℂ q) [Fact d.Prime] (hs : 0 ≤ s.re) :
    ‖spill χ U d s‖ ≤ ∑ p ∈ beyond U, Λ p.2 := by
  rw [spill_exact]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun p hp => ?_
  have h := mem_product.mp (mem_filter.mp hp).1
  have hn : 0 < p.1 * p.2 := Nat.mul_pos (mem_Ioc.mp h.1).1 (mem_Ioc.mp h.2).1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
  apply mul_le_of_le_one_left vonMangoldt_nonneg
  simpa [dirTerm,seriesTerm] using term_bound (c:=fun i => quadTwist χ d i)
    hn ((quadTwist χ d).norm_le_one _) hs

omit [NeZero q] in
theorem spill_left (χ : DirichletCharacter ℂ q) (hC : 0 ≤ C) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {U : ℕ} {D : Finset ℕ}, 1 ≤ U → RowMean U D C →
      ∀ z : ℂ, z.re = 2⁻¹ →
      ∑ d ∈ D, ‖spill χ U d z‖ ≤ D.card * (B * (U:ℝ)^a) := by
  obtain ⟨A,hA,h₁⟩ := critical_short hC ha
  obtain ⟨B,hB,h₂⟩ := log_mean hC ha
  refine ⟨1 + A + B + B,by positivity,?_⟩
  intro U D hu hm z hz
  have ht : 1 ≤ (U:ℝ)^a := Real.one_le_rpow (by exact_mod_cast hu) ha.le
  have he (x y v : ℂ) :
      ‖x*y-v‖ ≤ (U:ℝ)^a + ‖x‖^2 + ‖y‖^2 + ‖v‖^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖+‖y‖),sq_nonneg (‖v‖-1/2)]
  apply (sum_le_sum (s:=D) (fun d _ => he (direct χ U d z)
    (primePoly χ U d z) (logPoly χ U d z))).trans
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact (add_le_add (add_le_add (add_le_add (le_refl _)
    (h₁ hm (χ ·) (fun _ => χ.norm_le_one _) z hz)) (h₂ hm _ (logSmall_prime χ) z hz))
    (h₂ hm _ (logSmall_log χ) z hz)).trans_eq (by ring)

theorem spill_mean (χ : DirichletCharacter ℂ q) (hC : 0 ≤ C)
    (hα : 0 < α) (hσ : α < σ - 1/2) (b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {U : ℕ} {D : Finset ℕ}, 1 ≤ U → RowMean U D C →
      (∀ d ∈ D, d.Prime) → ∀ s : ℂ, σ ≤ s.re → s.re ≤ b →
      (U:ℝ)^α * ∑ d ∈ D, ‖spill χ U d s‖ ≤ D.card * B := by
  obtain ⟨a,R,ha,hR,hb,hw⟩ := choose_edges hα hσ b
  obtain ⟨A,hA,hl⟩ := spill_left χ hC ha
  let B := 2*zHalf^2
  have hB : 0 ≤ B := by unfold B;positivity
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro U D hu hm hp s hlo hup
  let N : ℝ := D.card * (A+B)
  have hs : s.re ∈ Set.Icc (2⁻¹:ℝ) R := ⟨by linarith,hup.trans hb⟩
  apply le_trans _ (pay_edges (by exact_mod_cast hu : (1:ℝ) ≤ U)
    (show 0 ≤ N by unfold N; positivity) hR hs (hw s.re hlo hs.2))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine l1_lines D (spill χ U) hR hs (fun d _ => (spill_diff χ U d).differentiableOn) ?_ ?_ ?_
  · intro d hd
    let _ : Fact d.Prime := ⟨hp d hd⟩
    exact ⟨_,fun z hz => spill_cap χ (by linarith [hz.1])⟩
  · intro z hz
    apply (hl hu hm z hz).trans
    unfold N
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))
      (Nat.cast_nonneg _)
  · intro z hz
    unfold N
    rw [mul_assoc,←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun d hd => ?_
    let _ : Fact d.Prime := ⟨hp d hd⟩
    exact (spill_right χ hu hR hz).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveSharedV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open ArithmeticFunction
open scoped LSeries.notation
variable {q U d : ℕ} [NeZero q] {s : ℂ} {ε R α : ℝ}
open Metric
variable {K : Set ℂ}

def MeanControl (ε : ℝ) (P : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ U : ℕ in atTop, ∃ cost : ℕ → ℝ,
    (∑ d ∈ fullWindow ε U, cost d ≤ (fullWindow ε U).card * B) ∧
    ∀ d ∈ fullWindow ε U, 0 ≤ cost d ∧ ∀ b : ℝ, cost d ≤ b → P U d b

theorem MeanControl.finite {ι : Type*} [Fintype ι] {P : ι → ℕ → ℕ → ℝ → Prop}
    (h : ∀ i, MeanControl ε (P i)) :
    MeanControl ε (fun U d b => ∀ i, P i U d b) := by
  classical
  unfold MeanControl at h
  choose B hB ht using h
  refine ⟨∑ i, B i,sum_nonneg (fun i _ => hB i),?_⟩
  filter_upwards [eventually_all.mpr ht] with U hU
  choose c hc hp using hU
  refine ⟨fun d => ∑ i, c i d,?_,?_⟩
  · rw [sum_comm,mul_sum]
    exact sum_le_sum (fun i _ => hc i)
  · intro d hd
    have hn : ∀ i ∈ (univ : Finset ι), 0 ≤ c i d := fun i _ => (hp i d hd).1
    exact ⟨sum_nonneg hn,fun b hb i => (hp i d hd).2 b ((single_le_sum hn (mem_univ i)).trans hb)⟩

theorem MeanControl.pair {P T : ℕ → ℕ → ℝ → Prop}
    (hp : MeanControl ε P) (ht : MeanControl ε T) :
    MeanControl ε (fun U d b => P U d b ∧ T U d b) := by
  obtain ⟨A,hA,ha⟩ := hp
  obtain ⟨B,hB,hb⟩ := ht
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with U hu hv
  obtain ⟨f,hf,h⟩ := hu
  obtain ⟨g,hg,k⟩ := hv
  refine ⟨fun d => f d + g d,?_,?_⟩
  · rw [sum_add_distrib,mul_add];exact add_le_add hf hg
  · intro d hd
    obtain ⟨x,hx⟩ := h d hd
    obtain ⟨y,hy⟩ := k d hd
    exact ⟨add_nonneg x y,fun b h' => ⟨hx b (le_trans (le_add_of_nonneg_right y) h'),
      hy b (le_trans (le_add_of_nonneg_left x) h')⟩⟩

theorem MeanControl.mono {P T : ℕ → ℕ → ℝ → Prop} (hp : MeanControl ε P)
    (h : ∀ᶠ U : ℕ in atTop, ∀ d ∈ fullWindow ε U, ∀ b, 0 ≤ b → P U d b → T U d b) :
    MeanControl ε T := by
  obtain ⟨A,hA,ha⟩ := hp
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,h] with U hu hU
  obtain ⟨f,hf,k⟩ := hu
  exact ⟨f,hf,fun d hd => ⟨(k d hd).1,fun b hb =>
    hU d hd b ((k d hd).1.trans hb) ((k d hd).2 b hb)⟩⟩

lemma logShort_mean {σ C : ℝ} (hC : 0 ≤ C) (hσ : 1/2 < σ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {U : ℕ} {D : Finset ℕ}, RowMean U D C →
      ∀ (c : ℕ → ℂ), logSmall c → ∀ s : ℂ, σ ≤ s.re →
        ∑ d ∈ D, ‖short c U d s‖^2 ≤ D.card * A := by
  let a := (σ-1/2)/2
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨A,hA,h⟩ := short_mean (show 1/2 < σ-a by unfold a;linarith)
  refine ⟨C*(A*a⁻¹^2),by positivity,?_⟩
  intro U D hD c hc s hs
  apply h hC hD c s
  intro n hn
  have hp := (mem_Ioc.mp hn).1
  apply (term_bound hp ((hc n hp).trans (Real.log_le_rpow_div (Nat.cast_nonneg n) ha)) hs).trans
  rw [div_eq_inv_mul,mul_assoc,← Real.rpow_add (by positivity : (0:ℝ) < n),
    show a + -σ = -(σ-a) by ring]

omit [NeZero q] in
theorem primes_control (χ : DirichletCharacter ℂ q) (he : 0 < ε)
    (hα : 0 < α) (hK : IsCompact K) (hs : ∀ s ∈ K, α < s.re - 1/2) :
    MeanControl ε (fun U d b => ∀ s ∈ K, ‖primePoly χ U d s‖^2 ≤ b) := by
  let f := fun U d s => ‖primePoly χ U d s‖^2
  have hreg : ∀ᶠ U : ℕ in atTop, ∀ d ∈ fullWindow ε U, Continuous (f U d) ∧
      ∀ z w : ℂ, ∀ {r : ℝ}, 0 < r → dist w z ≤ r/2 →
        f U d w ≤ 2 * Real.circleAverage (f U d) z r := by
    apply Eventually.of_forall
    intro U d _
    have hd : Differentiable ℂ (primePoly χ U d) := short_diff _ _ _
    exact ⟨hd.continuous.norm.pow 2,fun _ _ => disk_bound_two hd⟩
  have hp (T : Set ℂ) (ht : IsCompact T) (h : ∀ s ∈ T, α < s.re - 1/2) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ U : ℕ in atTop, ∀ s ∈ T,
        ∑ d ∈ fullWindow ε U, f U d s ≤ (fullWindow ε U).card * A := by
    obtain ⟨σ,_,hσ,hb⟩ := compact_edges ht h
    obtain ⟨C,_,hC,_,hF⟩ := full_mean he
    obtain ⟨A,hA,hm⟩ := logShort_mean hC.le (show 1/2 < σ by linarith)
    refine ⟨A,hA,?_⟩
    filter_upwards [hF] with U hu
    exact fun s hz => hm hu.2.2 _ (logSmall_prime χ) s (hb s hz).1
  obtain ⟨B,hB,h⟩ := compact_max f (fun _ _ _ => sq_nonneg _) hreg (fun {T} => hp T) hK hs
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with U hu
  obtain ⟨c,hc,hc'⟩ := hu
  exact ⟨c,hc,fun d hd => ⟨(hc' d hd).1,fun _ hb s hz => ((hc' d hd).2 s hz).trans hb⟩⟩

theorem spill_control (χ : DirichletCharacter ℂ q) (he : 0 < ε)
    (hα : 0 < α) (hK : IsCompact K) (hs : ∀ s ∈ K, α < s.re - 1/2) :
    MeanControl ε (fun U d b => ∀ s ∈ K, (U:ℝ)^α * ‖spill χ U d s‖ ≤ b) := by
  let f := fun (U d : ℕ) s => (U:ℝ)^α * ‖spill χ U d s‖
  have hreg : ∀ᶠ U : ℕ in atTop, ∀ d ∈ fullWindow ε U, Continuous (f U d) ∧
      ∀ z w : ℂ, ∀ {r : ℝ}, 0 < r → dist w z ≤ r/2 →
        f U d w ≤ 2 * Real.circleAverage (f U d) z r := by
    apply Eventually.of_forall
    intro U d _
    have hd := spill_diff χ U d
    refine ⟨continuous_const.mul hd.continuous.norm,?_⟩
    intro z w r hr hw
    change _ ≤ 2 * Real.circleAverage (fun s => ((U:ℝ)^α) • ‖spill χ U d s‖) z r
    rw [Real.circleAverage_fun_smul,smul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (disk_l1 hd hr hw) (by positivity)
  have hp (T : Set ℂ) (ht : IsCompact T) (h : ∀ s ∈ T, α < s.re - 1/2) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ U : ℕ in atTop, ∀ s ∈ T,
        ∑ d ∈ fullWindow ε U, f U d s ≤ (fullWindow ε U).card * A := by
    obtain ⟨σ,b,hσ,hb⟩ := compact_edges ht h
    obtain ⟨C,_,hC,_,hF⟩ := full_mean he
    obtain ⟨A,hA,hm⟩ := spill_mean χ hC.le hα hσ b
    refine ⟨A,hA,?_⟩
    filter_upwards [hF,eventually_ge_atTop 1] with U hu hU
    intro s hz
    unfold f
    rw [←mul_sum]
    exact hm hU hu.2.2 (fun d hd => (in_full.mp hd).2.2.1) s (hb s hz).1 (hb s hz).2
  obtain ⟨B,hB,h⟩ := compact_max f (fun _ _ _ => by unfold f;positivity) hreg
    (fun {T} => hp T) hK hs
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with U hu
  obtain ⟨c,hc,hc'⟩ := hu
  exact ⟨c,hc,fun d hd => ⟨(hc' d hd).1,fun _ hb s hz => ((hc' d hd).2 s hz).trans hb⟩⟩

theorem expense_control (χ : DirichletCharacter ℂ q) (he : 0 < ε)
    (hα : 0 < α) (hK : IsCompact K) (hs : ∀ s ∈ K, α < s.re - 1/2) :
    MeanControl ε (fun U d b => ∀ s ∈ K, expense χ α U d s ≤ b) := by
  obtain ⟨B,hB,h⟩ := compact_mean χ he hα hK hs
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with U hu
  obtain ⟨c,hc,hc'⟩ := hu
  exact ⟨c,hc,fun d hd => ⟨(hc' d hd).1,fun _ hb s hz => ((hc' d hd).2 s hz).trans hb⟩⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveTrackV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open ArithmeticFunction
variable {q U d : ℕ} [NeZero q] {s : ℂ} {ε R α : ℝ}
open Metric
variable {K : Set ℂ} {b : ℝ}

def Within (χ : DirichletCharacter ℂ q) (α : ℝ) (K : Set ℂ) (U d : ℕ) (b : ℝ) : Prop :=
  ∀ s ∈ K, expense χ α U d s ≤ b ∧
    ‖primePoly χ U d s‖^2 ≤ b ∧ (U:ℝ)^α * ‖spill χ U d s‖ ≤ b ∧
    (U:ℝ)^α * ‖deriv (remainder false χ U d) s‖ ≤ b

lemma MeanControl.enlarge {P T : ℕ → ℕ → ℝ → Prop} (hp : MeanControl ε P)
    {v : ℝ} (hv : 1 ≤ v)
    (h : ∀ᶠ U : ℕ in atTop, ∀ d ∈ fullWindow ε U, ∀ b, 0 ≤ b →
      P U d b → ∀ B, v*b ≤ B → T U d B) :
    MeanControl ε T := by
  obtain ⟨A,hA,ha⟩ := hp
  have hv' : 0 ≤ v := by linarith
  refine ⟨v*A,mul_nonneg hv' hA,?_⟩
  filter_upwards [ha,h] with U hu hU
  obtain ⟨c,hc,hc'⟩ := hu
  refine ⟨fun d => v*c d,?_,fun d hd => ⟨mul_nonneg hv' (hc' d hd).1,
    hU d hd (c d) (hc' d hd).1 ((hc' d hd).2 _ le_rfl)⟩⟩
  rw [←mul_sum,mul_left_comm _ v]
  exact mul_le_mul_of_nonneg_left hc hv'

lemma of_expense (χ : DirichletCharacter ℂ q) (h : expense χ α U d s ≤ b) :
    ‖direct χ U d s‖^2 ≤ b ∧ ‖inverseSum χ U d s‖^2 ≤ b ∧
    (U:ℝ)^α * ‖remainder false χ U d s‖ ≤ b ∧
    (U:ℝ)^α * ‖remainder true χ U d s‖ ≤ b := by
  rw [expense,mul_add] at h
  have hu : 0 ≤ (U:ℝ)^α := by positivity
  have hx := mul_nonneg hu (norm_nonneg (remainder false χ U d s))
  have hy := mul_nonneg hu (norm_nonneg (remainder true χ U d s))
  have hp := sq_nonneg ‖direct χ U d s‖
  have hi := sq_nonneg ‖inverseSum χ U d s‖
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem within_mean (χ : DirichletCharacter ℂ q) (he : 0 < ε)
    (hα : 0 < α) (hK : IsCompact K) (hs : ∀ s ∈ K, α < s.re - 1/2) :
    MeanControl ε (Within χ α K) := by
  have ho : IsOpen {s : ℂ | α < s.re - 1/2} :=
    isOpen_lt continuous_const (Complex.continuous_re.sub continuous_const)
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open ho (fun s h => hs s h)
  have h := expense_control χ he hα (hK.cthickening (r:=r)) (fun _ h => hsub h)
  apply ((h.pair (primes_control χ he hα hK hs)).pair
    (spill_control χ he hα hK hs)).enlarge (le_max_left 1 r⁻¹)
  filter_upwards [eventually_ge_atTop q] with U hq
  rintro d hd b hb ⟨⟨hc,hp⟩,hf⟩ B hB s hsk
  have hv := (mul_le_mul_of_nonneg_right (le_max_left 1 r⁻¹) hb).trans hB
  rw [one_mul] at hv
  have hg := remainder_diff false χ hq hd
  refine ⟨(hc s (self_subset_cthickening K hsk)).trans hv,(hp s hsk).trans hv,
    (hf s hsk).trans hv,?_⟩
  have hu : 0 < (U:ℝ)^α := by
    have := (NeZero.one_le (n:=q)).trans hq
    positivity
  have hbound (z : ℂ) (hz : z ∈ sphere s r) :
      ‖remainder false χ U d z‖ ≤ b / (U:ℝ)^α := by
    rw [le_div_iff₀ hu,mul_comm]
    exact (of_expense χ (hc z (closedBall_subset_cthickening hsk r
      (sphere_subset_closedBall hz)))).2.2.1
  apply (mul_le_mul_of_nonneg_left (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    hr hg.diffContOnCl hbound) hu.le).trans
  rw [←mul_div_assoc,mul_div_cancel₀ _ hu.ne',div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 r⁻¹) hb).trans hB

lemma invertible_estimate {L M : ℂ} {u b : ℝ} (hu : 0 < u) (hb : 0 ≤ b)
    (hbig : 2*b ≤ u) (hi : ‖M‖^2 ≤ b) (he : u*‖1-L*M‖ ≤ b) :
    1 ≤ (2*(b+1))*‖L‖ ∧ L ≠ 0 ∧ ‖L⁻¹‖ ≤ 2*(b+1) ∧
    u*‖L⁻¹-M‖ ≤ 2*(b+1)*b := by
  have hm : ‖M‖ ≤ b+1 := by nlinarith [sq_nonneg (‖M‖-1/2)]
  have he' : ‖1-L*M‖ ≤ 1/2 := by nlinarith
  have ht := norm_add_le (1-L*M) (L*M)
  rw [sub_add_cancel,norm_one,norm_mul] at ht
  have h1 : 1 ≤ (2*(b+1))*‖L‖ := by nlinarith [mul_le_mul_of_nonneg_left hm (norm_nonneg L)]
  have hl : L ≠ 0 := by
    intro h0
    rw [h0,norm_zero,mul_zero] at h1
    exact not_le_of_gt zero_lt_one h1
  have hn : ‖L⁻¹‖ ≤ 2*(b+1) := by
    rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr hl)]
    exact h1
  refine ⟨h1,hl,hn,?_⟩
  rw [show L⁻¹-M = L⁻¹*(1-L*M) by rw [mul_sub,mul_one,←mul_assoc,inv_mul_cancel₀ hl,one_mul],
    norm_mul,mul_left_comm]
  exact mul_le_mul hn he (by positivity) (by positivity)

lemma quotient_estimate {L P D E V : ℂ} {u b : ℝ}
    (hu : 0 < u) (hb : 0 ≤ b) (hl : L ≠ 0) (hi : ‖L⁻¹‖ ≤ 2*(b+1))
    (hv : ‖V‖^2 ≤ b) (hp : u*‖L-P‖ ≤ b) (hf : u*‖P*V-E‖ ≤ b)
    (hd : u*‖D+E‖ ≤ b) :
    u * ‖D/L + V‖ ≤ 2*(b+1)*(b+b*(b+1)+b) := by
  have hv' : ‖V‖ ≤ b+1 := by nlinarith [sq_nonneg (‖V‖-1/2)]
  have hh : D/L + V = L⁻¹ * ((D+E) + (L-P)*V + (P*V-E)) := by
    field_simp
    ring
  rw [hh,norm_mul,mul_left_comm]
  apply mul_le_mul hi _ (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) (le_refl _))) hu.le).trans
  rw [norm_mul,mul_add,mul_add,← mul_assoc u ‖L-P‖]
  exact add_le_add (add_le_add hd (mul_le_mul hp hv' (norm_nonneg _) hb)) hf

def charge (b : ℝ) : ℝ := 2*(b+1)*(b+b*(b+1)+b+1)

lemma charge_bounds (hb : 0 ≤ b) :
    2*(b+1) ≤ charge b ∧ 2*(b+1)*b ≤ charge b ∧
    2*(b+1)*(b+b*(b+1)+b) ≤ charge b := by
  unfold charge
  refine ⟨le_mul_of_one_le_right (by positivity) ?_,
    mul_le_mul_of_nonneg_left ?_ (by positivity),mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  all_goals nlinarith

lemma Tracks.ne {χ : DirichletCharacter ℂ q} {B : ℝ}
    (h : Tracks χ α U d s B) : twL χ d s ≠ 0 := by
  intro h0
  have hh := h.lower
  rw [h0,norm_zero,mul_zero] at hh
  exact not_le_of_gt zero_lt_one hh

lemma Tracks.ent {χ : DirichletCharacter ℂ q} {B : ℝ}
    (h : Tracks χ α U d s B) [Fact d.Prime] (hq : q ≤ U) (hd : d ∈ fullWindow ε U) :
    entL (quadTwist χ d) s ≠ 0 := by
  rw [entL,ite_eq_right (twist_valid χ hq hd),←twL_prime]
  exact h.ne

theorem within_tracks (χ : DirichletCharacter ℂ q)
    (hq : q ≤ U) (hd : d ∈ fullWindow ε U) (hb : 0 ≤ b)
    (hbig : 2*b ≤ (U:ℝ)^α) (h : Within χ α K U d b) (hk : s ∈ K) :
    Tracks χ α U d s (charge b) := by
  let _ : Fact d.Prime := ⟨(in_full.mp hd).2.2.1⟩
  have hu : 0 < (U:ℝ)^α := by
    have := (NeZero.one_le (n:=q)).trans hq
    positivity
  obtain ⟨hex,hv,hf,hder⟩ := h s hk
  obtain ⟨hp,hm,hc,hi⟩ := of_expense χ hex
  change (U:ℝ)^α * ‖twL χ d s - direct χ U d s‖ ≤ b at hc
  change (U:ℝ)^α * ‖1 - twL χ d s * inverseSum χ U d s‖ ≤ b at hi
  obtain ⟨hlo,hne,hinv,hei⟩ := invertible_estimate hu hb hbig hm hi
  obtain ⟨hc₁,hc₂,hc₃⟩ := charge_bounds hb
  refine ⟨?_,hlo.trans (mul_le_mul_of_nonneg_right hc₁ (norm_nonneg _)),
    hc.trans (le_trans (by linarith) hc₁),hei.trans hc₂,?_,?_,?_⟩
  · have hr : ‖twL χ d s - direct χ U d s‖ ≤ 1/2 := by nlinarith
    have he := norm_add_le (twL χ d s - direct χ U d s) (direct χ U d s)
    rw [sub_add_cancel] at he
    exact he.trans (le_trans (by nlinarith [sq_nonneg (‖direct χ U d s‖-1/2)]) hc₁)
  · exact le_trans (by nlinarith [sq_nonneg (‖primePoly χ U d s‖-1/2)]) hc₁
  · have ht : Differentiable ℂ (twL χ d) := by
      rw [twL_prime]; exact DirichletCharacter.differentiable_LFunction (twist_valid χ hq hd)
    have hp' : Differentiable ℂ (direct χ U d) := short_diff _ _ _
    change (U:ℝ)^α * ‖deriv (twL χ d - direct χ U d) s‖ ≤ b at hder
    rw [deriv_sub (ht s) (hp' s),direct_deriv,sub_neg_eq_add] at hder
    rw [logDeriv_apply]
    exact (quotient_estimate hu hb hne hinv hv hc hf hder).trans hc₃
  · have hsmall : ‖1-twL χ d s * inverseSum χ U d s‖ ≤ 1/2 := by nlinarith
    have hz (x : ℂ) : (2:ℝ) ≤ ‖1+x‖ + ‖1-x‖ := by
      have h' := norm_add_le (1+x) (1-x)
      rw [show (1+x)+(1-x) = 2 by ring] at h'
      simpa only [Complex.norm_ofNat] using h'
    linarith only [hz (twL χ d s * inverseSum χ U d s),hsmall]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveSlopesV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open ArithmeticFunction
open scoped LSeries.notation
variable {q U d : ℕ} [NeZero q] {s : ℂ} {ε R α : ℝ}
variable {k n : ℕ} {β C : ℝ}

def tailWeight (β α : ℝ) (k : ℕ) := (k:ℝ)^(-(β+α))

def weightSum (β α : ℝ) := ∑' k : ℕ, tailWeight β α k

lemma weight_nonneg (β α : ℝ) (k : ℕ) : 0 ≤ tailWeight β α k := by
  unfold tailWeight;positivity

lemma weightSum_nonneg (β α : ℝ) : 0 ≤ weightSum β α :=
  tsum_nonneg (weight_nonneg β α)

lemma weight_le (hb : 1 < β+α) (U : ℕ) :
    ∑ k ∈ Ioc 0 U, tailWeight β α k ≤ weightSum β α := by
  have h : Summable (tailWeight β α) := Real.summable_nat_rpow.mpr (by linarith)
  exact h.sum_le_tsum _ (fun k _ => weight_nonneg _ _ _)

def tailRow (χ : DirichletCharacter ℂ q) (α : ℝ) (k n : ℕ) : ℂ :=
  if k < n then ((k:ℝ)^α:ℝ) * seriesTerm (fun i => χ i * (Λ i : ℂ)) 1 n else 0

omit [NeZero q] in
theorem tail_row_eq (χ : DirichletCharacter ℂ q) (α : ℝ) (hk : k ≤ U) (d : ℕ) :
    ∑ n ∈ Ioc 0 U, tailRow χ α k n * (symbol d n : ℂ) =
      ((k:ℝ)^α:ℝ) * (primePoly χ U d 1 - primePoly χ k d 1) := by
  unfold primePoly weightedShort short twistPoly tailRow
  conv_rhs => rw [←sum_Ioc_consecutive _ (Nat.zero_le k) hk,add_sub_cancel_left]
  simp only [ite_mul,zero_mul,←sum_filter]
  rw [show (Ioc 0 U).filter (fun x => k < x) = Ioc k U by
    ext n; simp only [mem_filter,mem_Ioc]; omega,mul_sum]
  exact sum_congr rfl fun n _ => mul_assoc _ _ _

omit [NeZero q] in
lemma tail_row_bound (χ : DirichletCharacter ℂ q) (hα : 0 < α)
    {t : ℝ} (ht : 0 < t) (hn : 0 < n) (k : ℕ) :
    ‖tailRow χ α k n‖ ≤ t⁻¹ * (n:ℝ)^(-(1-α-t)) := by
  unfold tailRow
  split_ifs with h
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hc := (logSmall_prime χ n hn).trans (Real.log_le_rpow_div (Nat.cast_nonneg _) ht)
    apply (mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h.le) hα.le)
      (term_bound (s:=1) hn hc Complex.one_re.ge) (norm_nonneg _) (by positivity)).trans_eq
    rw [div_eq_inv_mul,mul_assoc,←Real.rpow_add (by positivity : (0:ℝ) < n),
      mul_left_comm,←Real.rpow_add (by positivity : (0:ℝ) < n)]
    rw [show α + (t + -1) = -(1-α-t) by ring]
  · rw [norm_zero];positivity

def tailStep (χ : DirichletCharacter ℂ q) (α : ℝ) (U d k : ℕ) :=
  (k:ℝ)^α * ‖primePoly χ U d 1 - primePoly χ k d 1‖

def tailCost (χ : DirichletCharacter ℂ q) (β α : ℝ) (U d : ℕ) :=
  ∑ k ∈ Ioc 0 U, tailWeight β α k * (tailStep χ α U d k)^2

omit [NeZero q] in
theorem tail_mean (χ : DirichletCharacter ℂ q) (hC : 0 ≤ C)
    (hα : 0 < α) (ha : α < 1/2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {U : ℕ} {D : Finset ℕ}, RowMean U D C →
      ∀ k ≤ U, ∑ d ∈ D, (tailStep χ α U d k)^2 ≤ D.card * A := by
  let t := (1/2-α)/2
  have ht : 0 < t := by unfold t;linarith
  obtain ⟨A,hA,h⟩ := packet_envelope.{0} (show 1/2 < 1-α-t by unfold t;linarith)
  refine ⟨C*(A*t⁻¹^2),by positivity,?_⟩
  intro U D hD k hk
  let a := fun (_ : Unit) => tailRow χ α k
  have hp := h Unit {()} (Ioc 0 U) a (fun _ => t⁻¹) (fun _ hn => (mem_Ioc.mp hn).1)
    (fun _ _ _ hn => tail_row_bound χ hα ht (mem_Ioc.mp hn).1 k)
  rw [sum_singleton] at hp
  have hh := hD {()} (Ioc 0 U) a (interval_packets fun _ hn => mem_Ioc.mp hn)
  have he (d : ℕ) : rows {()} (Ioc 0 U) a d = (tailStep χ α U d k)^2 := by
    rw [rows,sum_singleton,tailStep]
    unfold a
    rw [tail_row_eq χ α hk,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  simp only [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hC)
    (Nat.cast_nonneg _))

omit [NeZero q] in
theorem tail_control (χ : DirichletCharacter ℂ q) (he : 0 < ε)
    (hα : 0 < α) (ha : α < 1/2) (hb : 1 < β+α) :
    MeanControl ε (fun U d b => tailCost χ β α U d ≤ b) := by
  obtain ⟨C,_,hC,_,hF⟩ := full_mean he
  obtain ⟨A,hA,h⟩ := tail_mean χ hC.le hα ha
  have hZ := weightSum_nonneg β α
  refine ⟨weightSum β α * A,by positivity,?_⟩
  filter_upwards [hF] with U hu
  refine ⟨tailCost χ β α U,?_,?_⟩
  · unfold tailCost
    rw [sum_comm]
    simp only [←mul_sum]
    apply (sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left
      (h hu.2.2 k (mem_Ioc.mp hk).2) (weight_nonneg β α k))).trans
    rw [←sum_mul]
    exact (mul_le_mul_of_nonneg_right (weight_le hb U) (by positivity)).trans_eq (by ring)
  · exact fun _ _ => ⟨sum_nonneg (fun k _ => mul_nonneg (weight_nonneg β α k)
      (sq_nonneg _)),fun _ h => h⟩

lemma chain_weight (β α : ℝ) (hk : 0 < k) (x : ℝ) :
    (k:ℝ)^(-β) * x = tailWeight β α k * ((k:ℝ)^α * x) := by
  unfold tailWeight
  rw [←mul_assoc,←Real.rpow_add (by positivity : (0:ℝ) < k),
    show -(β+α)+α = -β by ring]

lemma tail_to_log {χ : DirichletCharacter ℂ q} {B : ℝ}
    (hα : 0 < α) (hb : 1 < β+α) (h : Tracks χ α U d 1 B) :
    ∑ k ∈ Ioc 0 U, (k:ℝ)^(-β) * ‖logDeriv (twL χ d) 1 + primePoly χ k d 1‖ ≤
      weightSum β α * (B+1) + tailCost χ β α U d := by
  let F := logDeriv (twL χ d) 1
  let V := fun k => primePoly χ k d 1
  have hB := (norm_nonneg _).trans h.upper
  have ht (k : ℕ) (hk : k ∈ Ioc 0 U) :
      (k:ℝ)^(-β)*‖F + V k‖ ≤ tailWeight β α k * (B+1) +
        tailWeight β α k * (tailStep χ α U d k)^2 := by
    obtain ⟨hp,hk⟩ := mem_Ioc.mp hk
    have he : (k:ℝ)^α * ‖F + V U‖ ≤ B :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr hk) hα.le) (norm_nonneg _)).trans h.approx_log
    have hg : ‖F + V k‖ ≤ ‖F + V U‖ + ‖V U - V k‖ := by
      simpa only [show F+V U - (V U - V k) = F+V k by ring]
        using norm_sub_le (F+V U) (V U-V k)
    rw [chain_weight β α hp,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg β α k)
    apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (k:ℝ)^α)).trans
    rw [mul_add]
    change (k:ℝ)^α * ‖F+V U‖ + tailStep χ α U d k ≤ _
    nlinarith [sq_nonneg (tailStep χ α U d k-1/2)]
  apply (sum_le_sum ht).trans
  rw [sum_add_distrib,←sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (weight_le hb U) (by positivity)) le_rfl

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveProjectionV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open ArithmeticFunction
open scoped LSeries.notation
variable {q U d : ℕ} [NeZero q] {s : ℂ} {ε R α : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {k : ℕ} {β B b : ℝ}

omit [NeZero q] in
theorem signed_eq (d : ℕ) [Fact d.Prime] (q n : ℕ) :
    signedClass d q n = primeClass q n * (chiK d n : ℝ) := by
  unfold signedClass primeClass lamK
  ring

lemma class_coeff (d : ℕ) [Fact d.Prime] (n : ℕ) :
    (signedClass d q n : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q, quadTwist ψ d n * (Λ n : ℂ) := by
  have hr := vonMangoldt.residueClass_apply (q:=q) (a:=1) isUnit_one n
  simp only [ZMod.inv_one,MulChar.map_one,one_mul] at hr
  rw [signedClass,Complex.ofReal_sub,primeClass,hr,lamK_apply,sum_sub_distrib]
  ring

lemma class_poly_eq (d : ℕ) [Fact d.Prime] (k : ℕ) (s : ℂ) :
    classPoly d q k s =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, primePoly χ k d s := by
  unfold classPoly primePoly
  simp only [weightedShort_eq,dirTerm,class_coeff]
  rw [sum_comm (s:=univ)]
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_div_assoc,Finset.sum_div]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem residual_project (hq : q ≤ U) (hd : d ∈ fullWindow ε U)
    [Fact d.Prime] (k : ℕ) (s : ℂ) :
    residualG d q k s = (q.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, (logDeriv (twL χ d) s + primePoly χ k d s) := by
  have he (χ : DirichletCharacter ℂ q) : entL (quadTwist χ d) = twL χ d := by
    rw [twL_prime,entL,ite_eq_right (twist_valid χ hq hd)]
  rw [residualG,Gq,baseG,class_poly_eq,sum_sub_distrib,sum_add_distrib]
  simp only [he]
  ring

lemma totient_avg (q : ℕ) [NeZero q] :
    (q.totient : ℝ)⁻¹ * (∑ _ : DirichletCharacter ℂ q, B) = B := by
  have hc := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card] at hc
  rw [sum_const,card_univ,hc,nsmul_eq_mul,←mul_assoc,
    inv_mul_cancel₀ (show (q.totient:ℝ) ≠ 0 by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'),
    one_mul]

lemma residual_norm (hq : q ≤ U) (hd : d ∈ fullWindow ε U)
    [Fact d.Prime] (k : ℕ) (s : ℂ) :
    ‖residualG d q k s‖ ≤ (q.totient : ℝ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, ‖logDeriv (twL χ d) s + primePoly χ k d s‖ := by
  rw [residual_project hq hd,norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem residual_scaled (hq : q ≤ U) (hd : d ∈ fullWindow ε U)
    [Fact d.Prime] (h : ∀ χ : DirichletCharacter ℂ q, Tracks χ α U d s B) :
    (U:ℝ)^α * ‖residualG d q U s‖ ≤ B := by
  apply (mul_le_mul_of_nonneg_left (residual_norm hq hd U s) (by positivity : 0 ≤ (U:ℝ)^α)).trans
  rw [mul_left_comm,mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum (fun χ _ => (h χ).approx_log))
    (by positivity : (0:ℝ) ≤ (q.totient:ℝ)⁻¹)).trans_eq (totient_avg q)

theorem residual_prefixes (hq : q ≤ U) (hd : d ∈ fullWindow ε U)
    [Fact d.Prime] (hα : 0 < α) (hb : 1 < β+α)
    (h : ∀ χ : DirichletCharacter ℂ q, Tracks χ α U d 1 B ∧ tailCost χ β α U d ≤ b) :
    ∑ k ∈ Ioc 0 U, (k:ℝ)^(-β)*‖residualG d q k 1‖ ≤ weightSum β α * (B+1) + b := by
  apply (sum_le_sum (fun k (_ : k ∈ Ioc 0 U) => mul_le_mul_of_nonneg_left
    (residual_norm hq hd k 1) (by positivity : 0 ≤ (k:ℝ)^(-β)))).trans
  simp only [mul_left_comm (b:=(q.totient:ℝ)⁻¹),←mul_sum]
  simp only [mul_sum (s:=univ)]
  rw [sum_comm (s:=Ioc 0 U)]
  rw [←totient_avg q (B:=weightSum β α * (B+1) + b)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun χ _ => (tail_to_log hα hb (h χ).1).trans
      (add_le_add (le_refl _) (h χ).2))) (by positivity)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveVolumeV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open ArithmeticFunction
open scoped LSeries.notation
variable {q U d : ℕ} [NeZero q] {s : ℂ} {ε R α : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {n : ℕ} {β B b : ℝ}

omit [NeZero q] in
lemma class_at_one (d : ℕ) [Fact d.Prime] (q k : ℕ) :
    classPoly d q k 1 = (harmonicMass (signedClass d q) k : ℂ) := by
  unfold classPoly harmonicMass pref
  simp only [Complex.cpow_one,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_natCast]

omit [NeZero q] in
lemma mass_gap (d : ℕ) [Fact d.Prime] (q k : ℕ) :
    harmonicMass (flow d q) k - harmonicMass (baseFlow q) k =
      -harmonicMass (signedClass d q) k := by
  unfold harmonicMass pref
  rw [←sum_sub_distrib,←sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [flow,baseFlow,ite_eq_right (mem_Ioc.mp hi).1.ne',signedClass]
  ring

lemma step_exact (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (hn : 0 < n) :
    stepGap d q n = -(residualG d q n 1).re := by
  simp only [stepGap,DiscreteZL.Lift.slope,ite_eq_right hn.ne',offset,baseOffset,residualG,class_at_one,
    Complex.add_re,Complex.sub_re,Complex.ofReal_re]
  linarith only [mass_gap d q n]

lemma aggregate_variation (hq : q ≤ U) (hd : d ∈ fullWindow ε U)
    [Fact d.Prime] (hα : 0 < α) (hb : 1 < β+α)
    (h : ∀ χ : DirichletCharacter ℂ q, Tracks χ α U d 1 B ∧ tailCost χ β α U d ≤ b) :
    variationGap d q β U ≤ weightSum β α * (B+1) + b := by
  apply le_trans _ (residual_prefixes hq hd hα hb h)
  refine sum_le_sum fun k hk => ?_
  rw [step_exact d q (mem_Ioc.mp hk).1,abs_neg]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)

lemma volume_exact (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (n : ℕ) :
    DiscreteZL.Lift.volume d q n - baseVolume q n = pref (stepGap d q) n := by
  unfold DiscreteZL.Lift.volume baseVolume area pref stepGap
  rw [sum_sub_distrib]

lemma variation_prefix {f : ℕ → ℝ} (hb : 0 ≤ β) (hn : n ≤ U) :
    ∑ k ∈ Ioc 0 n, |f k| ≤ (n:ℝ)^β * ∑ k ∈ Ioc 0 U, (k:ℝ)^(-β) * |f k| := by
  have hs : Ioc 0 n ⊆ Ioc 0 U := Ioc_subset_Ioc_right hn
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun k : ℕ => (k:ℝ)^(-β)*|f k|) (fun _ _ _ => by positivity)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have h := mem_Ioc.mp hk
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h.2) hb) (by positivity))
  rw [←mul_assoc,← Real.rpow_add (by exact_mod_cast h.1 : (0:ℝ) < k),
    add_neg_cancel,Real.rpow_zero,one_mul]

theorem volume_bound [Fact d.Prime] (hb : 0 ≤ β) (hn : n ≤ U)
    (h : variationGap d q β U ≤ B) :
    |DiscreteZL.Lift.volume d q n - baseVolume q n| ≤ B * (n:ℝ)^β := by
  rw [volume_exact,pref,mul_comm B]
  exact (abs_sum_le_sum_abs _ _).trans ((variation_prefix hb hn).trans
    (mul_le_mul_of_nonneg_left h (by positivity)))

lemma Tracks.ld_at_one {χ : DirichletCharacter ℂ q}
    (h : Tracks χ α U d 1 B) (hu : 1 ≤ U) (hα : 0 < α) :
    ‖logDeriv (twL χ d) 1‖ ≤ 2*B := by
  have ht : 1 ≤ (U:ℝ)^α := Real.one_le_rpow (by exact_mod_cast hu) hα.le
  have hh := (le_mul_of_one_le_left (norm_nonneg _) ht).trans h.approx_log
  have he := norm_sub_le (logDeriv (twL χ d) 1 + primePoly χ U d 1) (primePoly χ U d 1)
  rw [add_sub_cancel_right] at he
  exact he.trans ((add_le_add hh h.prime).trans_eq (by ring))

theorem centre_bound (hq : q ≤ U) (hd : d ∈ fullWindow ε U)
    [Fact d.Prime] (hα : 0 < α)
    (h : ∀ χ : DirichletCharacter ℂ q, Tracks χ α U d 1 B) :
    ‖Gq d q 1 - baseG q 1‖ ≤ 2*B := by
  have hz := residual_norm hq hd 0 1
  have he : classPoly d q 0 1 = 0 := by simp [classPoly]
  have hp (χ : DirichletCharacter ℂ q) : primePoly χ 0 d 1 = 0 := by
    simp [primePoly,weightedShort,short,twistPoly]
  simp only [residualG,he,hp,add_zero] at hz
  have hu := (NeZero.one_le (n:=q)).trans hq
  exact hz.trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) (fun χ _ => (h χ).ld_at_one hu hα))
    (by positivity : (0:ℝ) ≤ (q.totient:ℝ)⁻¹)).trans_eq (totient_avg q))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveRealV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open ArithmeticFunction
open scoped LSeries.notation
variable {q U d : ℕ} [NeZero q] {s : ℂ} {ε R α : ℝ}
open DiscreteZL DiscreteZL.Lift
variable {β B b x : ℝ} {n : ℕ}

theorem original_cut (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (x : ℝ) :
    primeRem d q x = rieszCut (lamK d q) x - Real.log x / q.totient - (Gq d q 1).re := by
  have hh : ∑ i ∈ Ioc 0 ⌊x⌋₊, lamK d q i / i * i = pref (lamK d q) ⌊x⌋₊ := by
    unfold pref
    refine sum_congr rfl fun i hi => div_mul_cancel₀ _ ?_
    exact Nat.cast_ne_zero.mpr (mem_Ioc.mp hi).1.ne'
  simp only [primeRem,lamSum,pow_zero,pow_one,mul_one,div_one,
    show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ by ext; simp; omega,hh]
  rfl

lemma floor_cell (hu : 1 ≤ U) (hx : 1 ≤ x) (hx' : x ≤ (U:ℝ)+1) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ U ∧ (n:ℝ) ≤ x ∧ x ≤ (n:ℝ)+1 := by
  by_cases h : x ≤ (U:ℝ)
  · exact ⟨⌊x⌋₊,Nat.le_floor (by simpa using hx : ((1:ℕ):ℝ) ≤ x),Nat.floor_le_of_le h,
      Nat.floor_le (by linarith), (Nat.lt_floor_add_one x).le⟩
  exact ⟨U,hu,le_rfl,(lt_of_not_ge h).le,hx'⟩

lemma riesz_cell (a : ℕ → ℝ) (hn : 1 ≤ n) (hx : (n:ℝ) ≤ x) (hy : x ≤ (n:ℝ)+1) :
    x * rieszCut a x = x * harmonicMass a n - pref a n := by
  have hx0 : x ≠ 0 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [rieszCut,mul_sub,mul_div_cancel₀ _ hx0]
  rcases hy.eq_or_lt with rfl | ht
  · rw [Nat.floor_add_one (Nat.cast_nonneg n),Nat.floor_natCast,
      show harmonicMass a (n+1) = harmonicMass a n + a (n+1) / (↑(n+1:ℕ):ℝ) from
        prefix_succ _ _,prefix_succ,Nat.cast_succ,mul_add,mul_div_cancel₀ _ hx0]
    ring
  · rw [(Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hx)).mpr ⟨hx,ht⟩]

omit [NeZero q] in
lemma gap_pref (d : ℕ) [Fact d.Prime] (q n : ℕ) :
    pref (flow d q) n - pref (baseFlow q) n =
      pref (lamK d q) n - pref (primeClass q) n := by
  unfold pref
  rw [←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [flow,baseFlow,ite_eq_right (mem_Ioc.mp hi).1.ne',sub_sub_sub_cancel_right]

omit [NeZero q] in
lemma gap_harmonic (d : ℕ) [Fact d.Prime] (q n : ℕ) :
    harmonicMass (flow d q) n - harmonicMass (baseFlow q) n =
      harmonicMass (lamK d q) n - harmonicMass (primeClass q) n := by
  unfold harmonicMass pref
  rw [←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [flow,baseFlow,ite_eq_right (mem_Ioc.mp hi).1.ne',←sub_div,sub_sub_sub_cancel_right]

theorem real_join (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]
    (hn : 1 ≤ n) (hx : (n:ℝ) ≤ x) (hy : x ≤ (n:ℝ)+1) :
    x * (primeRem d q x - baseRem q x) =
      pref (stepGap d q) n - ((n:ℝ)+1-x) * stepGap d q n - (Gq d q 1 - baseG q 1).re := by
  rw [←volume_exact,original_cut,baseRem,DiscreteZL.Lift.volume,baseVolume,
    area_formula,area_formula,stepGap,DiscreteZL.Lift.slope,DiscreteZL.Lift.slope,
    ite_eq_right (by omega : n ≠ 0),ite_eq_right (by omega : n ≠ 0)]
  rw [offset,baseOffset,Complex.sub_re]
  have hm := gap_harmonic d q n
  have he := gap_pref d q n
  rw [sub_eq_iff_eq_add.mp he]
  linear_combination riesz_cell (lamK d q) hn hx hy - riesz_cell (primeClass q) hn hx hy -
    x * hm

lemma last_step (f : ℕ → ℝ) (hn : 1 ≤ n)
    (hx : (n:ℝ) ≤ x) (hy : x ≤ (n:ℝ)+1) :
    |pref f n - ((n:ℝ)+1-x)*f n| ≤ ∑ k ∈ Ioc 0 n, |f k| := by
  cases n with
  | zero => omega
  | succ m =>
    have ht : 0 ≤ x - ↑(m+1:ℕ) := sub_nonneg.mpr hx
    have ht' : x - ↑(m+1:ℕ) ≤ 1 := by linarith
    rw [prefix_succ,sum_Ioc_succ_top (Nat.zero_le m),
      show pref f m + f (m+1) - ((↑(m+1:ℕ):ℝ)+1-x)*f (m+1) =
        pref f m + (x-↑(m+1:ℕ))*f (m+1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg ht]
    exact add_le_add (abs_sum_le_sum_abs _ _)
      (mul_le_of_le_one_left (abs_nonneg _) ht')

theorem real_bound [Fact d.Prime] (hb : 0 ≤ β) (hu : 1 ≤ U)
    (hv : variationGap d q β U ≤ B) (hc : ‖Gq d q 1 - baseG q 1‖ ≤ b)
    (hx : 1 ≤ x) (hy : x ≤ (U:ℝ)+1) :
    |x * (primeRem d q x - baseRem q x)| ≤ B*x^β + b := by
  obtain ⟨n,hn,hnU,hlo,hhi⟩ := floor_cell hu hx hy
  rw [real_join d q hn hlo hhi]
  apply (abs_sub _ _).trans
  refine add_le_add ((last_step (stepGap d q) hn hlo hhi).trans ?_)
    ((Complex.abs_re_le_norm _).trans hc)
  apply (variation_prefix hb hnU).trans
  rw [mul_comm B]
  exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hlo hb) hv
    (sum_nonneg fun _ _ => by positivity) (by positivity)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveRetainV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
variable {D : Finset ℕ}

lemma excessive (f : ℕ → ℝ) (hf : ∀ d ∈ D, 0 ≤ f d) (hδ : 0 < δ)
    (hs : ∑ d ∈ D, f d ≤ D.card * B) :
    ((D.filter (fun d => B/δ < f d)).card:ℝ) ≤ δ * D.card := by
  let S := D.filter (fun d => B/δ < f d)
  rcases S.eq_empty_or_nonempty with h|h
  · change (S.card:ℝ) ≤ _
    rw [h,card_empty,Nat.cast_zero];positivity
  have ht : ∑ _ ∈ S, B/δ < ∑ d ∈ S, f d :=
    sum_lt_sum_of_nonempty h (fun i hi => (mem_filter.mp hi).2)
  have hlt := ht.trans_le ((sum_le_sum_of_subset_of_nonneg (show S ⊆ D from filter_subset _ _)
    (fun d hd _ => hf d hd)).trans hs)
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,div_lt_iff₀ hδ] at hlt
  have hb : 0 < B := by
    have hnn : 0 ≤ D.card * B := (sum_nonneg hf).trans hs
    have hp : (0:ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr
      (h.mono (show S ⊆ D from filter_subset _ _)))
    have hge : 0 ≤ B := nonneg_of_mul_nonneg_right hnn hp
    exact lt_of_le_of_ne hge (fun heq => by rw [←heq] at hlt; simp at hlt)
  change (S.card:ℝ) ≤ _
  apply le_of_lt
  exact lt_of_mul_lt_mul_right (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlt :
    (S.card:ℝ)*B < δ*D.card*B) hb.le

theorem retain (he : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
    ∀ (P : ℕ → ℕ → ℝ → Prop), MeanControl ε P →
      ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ U : ℕ in atTop, ∀ (ι : Type*) (I : Finset ι)
        (T : Finset ℕ) (a : ι → ℕ → ℂ), packetSupport T U →
        ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ fullWindow ε U ∧
          (1-δ) * (fullWindow ε U).card ≤ (S.card:ℝ) ∧
          (U:ℝ)^(2+ε) ≤ S.card * (L * Real.log U) ∧
          ∀ d ∈ S, P U d b ∧ rows I T a d ≤ C * packetMass I T a := by
  obtain ⟨C,L,hC,hL,hD⟩ := full_mean he
  let θ := δ/2
  have ht : 0 < θ := half_pos hδ
  have he' := sub_pos.mpr hδ'
  refine ⟨C/θ,L/(1-δ),by positivity,by positivity,?_⟩
  intro P hp
  obtain ⟨A,hA,hf⟩ := hp
  refine ⟨A/θ,by positivity,?_⟩
  filter_upwards [hD,hf,eventually_ge_atTop 1] with U hU hu hu'
  obtain ⟨c,hc,hc'⟩ := hu
  intro ι I T a hs
  let D := fullWindow ε U
  let f := rows I T a
  let E := C * packetMass I T a
  let X := D.filter (fun d => A/θ < c d)
  let Y := D.filter (fun d => E/θ < f d)
  let S := D \ (X ∪ Y)
  have hx : (X.card:ℝ) ≤ θ * D.card :=
    excessive _ (fun d hd => (hc' d hd).1) ht hc
  have hy : (Y.card:ℝ) ≤ θ * D.card :=
    excessive _ (fun d _ => sum_nonneg fun _ _ => sq_nonneg _) ht (hU.2.2.many I a hs)
  have hsub : S ⊆ D := sdiff_subset
  have hsize : (1-δ)*D.card ≤ (S.card:ℝ) := by
    have hdy : D.card ≤ S.card + (X.card+Y.card) := card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_left (card_union_le X Y) _)
    have hdy' : (D.card:ℝ) ≤ S.card + ((X.card:ℝ)+Y.card) := by exact_mod_cast hdy
    unfold θ at hx hy
    linarith
  have hpos : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hU.1)
  refine ⟨S,card_pos.mp (Nat.cast_pos.mp ((mul_pos he' hpos).trans_le hsize)),hsub,hsize,?_,?_⟩
  · have hlog := Real.log_nonneg (show (1:ℝ) ≤ U by exact_mod_cast hu')
    apply hU.2.1.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ L/(1-δ)*Real.log U))
    change (D.card:ℝ) * _ ≤ _
    exact le_of_eq (by field_simp)
  · intro d hd
    obtain ⟨h,hn⟩ := mem_sdiff.mp hd
    have hm : c d ≤ A/θ := le_of_not_gt fun h' => hn
      (mem_union.mpr (.inl (mem_filter.mpr ⟨h,h'⟩)))
    have hr : f d ≤ E/θ := le_of_not_gt fun h' => hn
      (mem_union.mpr (.inr (mem_filter.mpr ⟨h,h'⟩)))
    exact ⟨(hc' d h).2 _ hm,hr.trans_eq (by unfold E; ring)⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end
