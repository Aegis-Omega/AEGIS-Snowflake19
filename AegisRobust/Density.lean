/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Theta

/-! Analytic control and reduction to odd squarefree indices. -/

@[expose] public section

/- AegisGqAnalyticV1 -/
section
namespace AegisOmega.GqAnalytic
open Complex DirichletCharacter
noncomputable section
variable {N : ℕ} [NeZero N]

lemma entL_ne_zero (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) : entL χ s ≠ 0 := by
  unfold entL
  split_ifs with hχ
  · obtain rfl | hs1 := eq_or_ne s 1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.2 hs1) (LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs)
  · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

end
end AegisOmega.GqAnalytic
end

/- AegisGqSeriesV1 -/
section
namespace AegisOmega.GqAnalytic
open Complex DirichletCharacter ArithmeticFunction
open scoped LSeries.notation
noncomputable section
variable {q : ℕ} [NeZero q] (d : ℕ) [Fact d.Prime]

omit [NeZero q] in
lemma quadTwist_apply (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    quadTwist ψ d n = ψ n * ((chiK d n : ℤ) : ℂ) := by
  unfold quadTwist
  rw [MulChar.mul_apply]
  by_cases hc : n.Coprime (q * d)
  · have h1 : IsCoprime (n : ℤ) ((q * d : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    have e1 := changeLevel_eq_cast_of_dvd' ψ (⟨d, rfl⟩ : q ∣ q * d) h1
    have e2 := changeLevel_eq_cast_of_dvd' ((chiK d).ringHomComp (algebraMap ℤ ℂ))
      (by simp : d ∣ q * d) h1
    simp only [Int.cast_natCast] at e1 e2
    rw [e1, e2, MulChar.ringHomComp_apply]
    simp
  · have hu : ¬ IsUnit ((n : ZMod (q * d))) := by
      rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hu, zero_mul]
    rcases Nat.coprime_mul_iff_right.not.mp hc |> not_and_or.mp with h | h
    · rw [MulChar.map_nonunit ψ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [show chiK d n = 0 from MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
      simp

lemma quadTwist_ne_one (hd2 : d ≠ 2) (hcop : q.Coprime d) (ψ : DirichletCharacter ℂ q) :
    quadTwist ψ d ≠ 1 := by
  intro h
  have hch : ringChar (ZMod d) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one hch
  obtain ⟨n, hn1, hn2⟩ := Nat.chineseRemainder hcop 1 b.val
  have hq : (n : ZMod q) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hn1
  have hdd : (n : ZMod d) = b := by
    rw [← ZMod.natCast_zmod_val b, ZMod.natCast_eq_natCast_iff]; exact hn2
  have hv : quadTwist ψ d n = -1 := by
    rw [quadTwist_apply, hq, MulChar.map_one, one_mul]
    simp only [chiK, hdd, hb]
    simp
  rw [h] at hv
  by_cases hu : IsUnit ((n : ZMod (q * d)))
  · rw [MulChar.one_apply hu] at hv; norm_num at hv
  · rw [MulChar.map_nonunit _ hu] at hv; norm_num at hv

lemma lamK_apply (n : ℕ) :
    (lamK d q n : ℂ) = (Nat.totient q : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
      (ψ n * (Λ n : ℂ) - quadTwist ψ d n * (Λ n : ℂ)) := by
  have hr := vonMangoldt.residueClass_apply (q := q) (a := 1) isUnit_one n
  simp only [ZMod.inv_one, MulChar.map_one, one_mul] at hr
  rw [lamK, Complex.ofReal_mul, hr]
  simp only [quadTwist_apply, Finset.sum_sub_distrib, ← Finset.sum_mul]
  push_cast
  ring

end
end AegisOmega.GqAnalytic
end

/- AegisTwistDensityV1 -/
section
noncomputable section
open Real Complex Filter Topology Nat Finset DirichletCharacter
open scoped NumberTheorySymbols
namespace AegisOmega.TwistBox
open AegisOmega.GqAnalytic AegisOmega.Twist
variable {N M d : ℕ}

lemma first_cond (χ ψ : DirichletCharacter ℂ N) [NeZero N]
    (hc : χ.conductor.Coprime ψ.conductor) :
    χ.conductor ∣ (χ * ψ).conductor := by
  have h := (conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹).trans (Nat.lcm_dvd_mul _ _)
  rw [mul_inv_cancel_right, conductor_inv] at h
  exact hc.dvd_mul_right.mp h

lemma cond_product (χ ψ : DirichletCharacter ℂ N) [NeZero N]
    (hc : χ.conductor.Coprime ψ.conductor) :
    (χ * ψ).conductor = χ.conductor * ψ.conductor := by
  apply Nat.dvd_antisymm ((conductor_mul_dvd_lcm_conductor _ _).trans (Nat.lcm_dvd_mul _ _))
  apply hc.mul_dvd_of_dvd_of_dvd (first_cond _ _ hc)
  rw [mul_comm]
  exact first_cond _ _ hc.symm

variable [NeZero M] [Fact d.Prime]

lemma primitive_twist (ψ : DirichletCharacter ℂ M) (hp : ψ.IsPrimitive)
    (hc : M.Coprime d) (hd : d ≠ 2) : (quadTwist ψ d).IsPrimitive := by
  let leg : DirichletCharacter ℂ d := (chiK d).ringHomComp (algebraMap ℤ ℂ)
  have hn : leg ≠ 1 := by
    intro h
    apply quadTwist_ne_one d hd hc (1 : DirichletCharacter ℂ M)
    unfold quadTwist
    change _ * changeLevel _ leg = 1
    rw [h, map_one, map_one, one_mul]
  have hcond : leg.conductor = d := by
    rcases (Nat.dvd_prime (Fact.out : d.Prime)).mp leg.conductor_dvd_level with hh|hh
    · exact False.elim (hn (eq_one_iff_conductor_eq_one.mpr hh))
    · exact hh
  have hψ : ψ.conductor = M := hp
  change (changeLevel (show M ∣ M * d by simp) ψ *
    changeLevel (show d ∣ M * d by simp) leg).conductor = M * d
  rw [cond_product, conductor_changeLevel, conductor_changeLevel, hψ, hcond]
  rwa [conductor_changeLevel, conductor_changeLevel, hψ, hcond]

lemma legendre_odd (h : d % 8 = 7) {n : ℕ} (hn : n ≠ 0) :
    (chiK d n : ℤ) = J(-d | ordCompl[2] n) := by
  have hd : _root_.Odd d := Nat.odd_iff.mpr (by omega)
  have hm : _root_.Odd (ordCompl[2] n) := coprime_two_left.mp (coprime_ordCompl prime_two hn)
  have ht : J(2 | d) = 1 := by
    rw [jacobiSym.at_two hd, ZMod.χ₈_nat_mod_eight, h]
    rfl
  have hq : J((n:ℤ) | d) = J((ordCompl[2] n : ℕ) | d) := by
    conv_lhs => rw [← ordProj_mul_ordCompl_eq_self n 2]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.pow_left,
      ht, one_pow, one_mul]
  change quadraticChar (ZMod d) n = _
  rw [← Int.cast_natCast, ← show legendreSym d n = quadraticChar (ZMod d) ((n:ℤ):ZMod d) from rfl,
    jacobiSym.legendreSym.to_jacobiSym, hq, jacobiSym.quadratic_reciprocity' hm hd]
  simp only [qrSign, ZMod.χ₄_nat_three_mod_four (show d % 4 = 3 by omega),
    ← jacobiSym.mul_left, neg_one_mul]

omit [NeZero M] in
lemma twist_weight (h : d % 8 = 7) (ψ : DirichletCharacter ℂ M) (n : ℕ+) :
    quadTwist ψ d n = jac (ψ ·) d n := by
  rw [quadTwist_apply, legendre_odd h n.ne_zero]
  rfl

omit [NeZero M] in
lemma energy_eq (h : d % 8 = 7) (ψ : DirichletCharacter ℂ M)
    (j : Fin 2) (T : ℝ) :
    energy j (quadTwist ψ d ·) T = energy j (jac (ψ ·) d) T := by
  simp only [energy, mass, mob, thetaSeries, gaussianTheta, twist_weight h ψ]

lemma descend [NeZero N] (ψ : DirichletCharacter ℂ M) (hm : M ∣ N)
    (hc : N.Coprime d) (hd : d ≠ 2) {s : ℂ} (hs : 0 < s.re)
    (hz : entL (quadTwist (ψ.changeLevel hm) d) s = 0) :
    (quadTwist ψ d).LFunction s = 0 := by
  have hn := quadTwist_ne_one d hd (hc.of_dvd_left hm) ψ
  have hl : quadTwist (ψ.changeLevel hm) d =
      changeLevel (Nat.mul_dvd_mul_right hm d) (quadTwist ψ d) := by
    simp [quadTwist, ← changeLevel_trans]
  rw [entL, ite_eq_right (quadTwist_ne_one d hd hc _), hl,
    LFunction_changeLevel _ _ (.inl hn)] at hz
  exact (mul_eq_zero.mp hz).resolve_right (prod_euler_factor_ne_zero _ hs.ne')

lemma twist_neg (h : d % 8 = 7) (ψ : DirichletCharacter ℂ M) :
    quadTwist ψ d (-1) = -ψ (-1) := by
  have hk : chiK d (-1) = -1 := by
    have hL := legendreSym.at_neg_one (show d ≠ 2 by omega)
    rw [ZMod.χ₄_nat_three_mod_four (show d % 4 = 3 by omega)] at hL
    simpa [legendreSym,chiK] using hL
  have he {a b : ℕ} [NeZero b] (hab : a ∣ b) (χ : DirichletCharacter ℂ a) :
      changeLevel hab χ (-1) = χ (-1) := by
    simpa [ZMod.cast_neg_one, (ZMod.natCast_eq_zero_iff b a).mpr hab] using
      changeLevel_eq_cast_of_dvd χ hab (-1)
  rw [quadTwist, MulChar.mul_apply, he, he, MulChar.ringHomComp_apply, hk]
  simp

lemma common_parity (ψ : DirichletCharacter ℂ M) :
    ∃ j : Fin 2, ∀ d : ℕ, ∀ [Fact d.Prime], d % 8 = 7 →
      quadTwist ψ d (-1) = (-1)^j.val := by
  rcases ψ.even_or_odd with he|ho
  · refine ⟨1, fun d _ h ↦ ?_⟩
    rw [twist_neg h, he]
    norm_num
  · refine ⟨0, fun d _ h ↦ ?_⟩
    rw [twist_neg h, ho]
    norm_num

variable {R e η : ℝ}

theorem one_cost [NeZero N] (ξ : DirichletCharacter ℂ N) (H : ℝ)
    (hR : 2 ≤ R) (he : 0 < e) :
    ∃ (W : ℝ → ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ T d, 0 ≤ W T d) ∧
      (∀ T ≥ (1:ℝ), ∑ d ∈ Ioc 0 ⌊T^2⌋₊, W T d ≤ C * T ^ (2+2*e)) ∧
      ∀ T ≥ (1:ℝ), ∀ d : ℕ, ∀ [Fact d.Prime], d % 8 = 7 → N.Coprime d →
        (N:ℝ) * d ≤ T ^ 2 → ∀ s : ℂ, 2⁻¹ ≤ s.re → |s.im| ≤ H →
        entL (quadTwist ξ d) s = 0 → T ^ (gain R * (s.re - 2⁻¹)) ≤ W T d := by
  obtain ⟨M,hm,ψ,hM,hp,rfl⟩ := exists_isPrimitive_changeLevel_eq ξ
  obtain ⟨j,hj⟩ := common_parity ψ
  obtain ⟨A,hA,ha⟩ := zero_energy j hR
  obtain ⟨B,hB,hb⟩ := energy_mean he
  obtain ⟨c,hc,hg⟩ := exists_pos_le_norm_gaussianMellin (j := j)
    (isCompact_Icc.reProdIm isCompact_Icc :
      IsCompact (Set.Icc (2⁻¹ : ℝ) 1 ×ℂ Set.Icc (-H) H))
    (fun _ h ↦ lt_of_lt_of_le (by norm_num) (Complex.mem_reProdIm.mp h).1.1)
  let W (T : ℝ) d := (A + energy j (jac (ψ ·) d) T) / c^2
  have hw (T : ℝ) (d : ℕ) : 0 ≤ W T d :=
    div_nonneg (add_nonneg hA (energy_nonneg _ _ _)) (sq_nonneg _)
  refine ⟨W, (A+B) / c^2, by positivity, hw, ?_, ?_⟩
  · intro T hT
    have ht : 0 < T := by linarith
    have hX : (⌊T^2⌋₊ : ℝ) ≤ T ^ (2+2*e) := by
      apply (Nat.floor_le (sq_nonneg T)).trans
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    dsimp only [W]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Nat.card_Ioc, Nat.sub_zero, div_mul_eq_mul_div, add_mul]
    exact div_le_div_of_nonneg_right (add_le_add (by rw [mul_comm A]; gcongr)
      (hb j (ψ ·) (fun n ↦ ψ.norm_le_one _) T ht)) (sq_nonneg _)
  · intro T hT d hp' h8 hn hq s hs ht hz
    have hd : d ≠ 2 := by omega
    have hc' := hn.of_dvd_left hm
    have hne := quadTwist_ne_one d hd hc' ψ
    have hroot := descend ψ hm hn hd (lt_of_lt_of_le (by norm_num) hs) hz
    have hr : s.re < 1 := lt_of_not_ge fun h ↦
      (quadTwist ψ d).LFunction_ne_zero_of_one_le_re (.inl hne) h hroot
    have hmin := hg s ⟨⟨hs,hr.le⟩,abs_le.mp ht⟩
    have hq' : ((M*d:ℕ):ℝ) ≤ T ^ 2 := by
      rw [Nat.cast_mul]
      apply le_trans _ hq
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd (NeZero.pos N) hm)
        (Nat.cast_nonneg _)
    have hdet := ha (by linarith : 0 < T) hq' hne (hj d h8) (primitive_twist ψ hp hc' hd) hs hroot
    rw [energy_eq h8 ψ] at hdet
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hmin 2) (by positivity)).trans hdet

def Bad (N : ℕ) [NeZero N] (η H : ℝ) (d : ℕ) : Prop :=
  ∃ (_hd : Fact d.Prime), d % 8 = 7 ∧ N.Coprime d ∧ ∃ (ξ : DirichletCharacter ℂ N) (s : ℂ),
    1/2 + η ≤ s.re ∧ |s.im| ≤ H ∧ entL (quadTwist ξ d) s = 0

lemma choose_edge {u : ℝ} (hu : 0 < u) (hh : 2*u < η) :
    ∃ R : ℝ, 2 ≤ R ∧ 2*u < gain R * η := by
  let R : ℝ := 2 + η / (η-2*u)
  have hd : 0 < η-2*u := by linarith
  have hη : 0 < η := by linarith
  have hR : 2 ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨R,hR,?_⟩
  rw [gain, div_mul_eq_mul_div, lt_div_iff₀ (by linarith : 0 < R - 2⁻¹)]
  have haux : R * (η-2*u) = 2*(η-2*u) + η := by
    dsimp only [R]; rw [add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith

open scoped Classical in
theorem scaled_count (N : ℕ) [NeZero N] (H : ℝ) {u : ℝ} (hu : 0 < u) (hh : 2*u < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T ≥ (1:ℝ), ∀ S : Finset ℕ, S ⊆ Ioc 0 ⌊T^2⌋₊ →
      (∀ d ∈ S, (N:ℝ) * d ≤ T^2 ∧ Bad N η H d) →
      (S.card : ℝ) ≤ D * T ^ (2 * (1-u)) := by
  obtain ⟨R,hR,hgain⟩ := choose_edge hu hh
  let e := (gain R * η - 2*u)/2
  have he : 0 < e := by dsimp [e]; linarith
  choose W C hC hp hb hcharge using fun χ : DirichletCharacter ℂ N ↦ one_cost χ H hR he
  refine ⟨∑ χ, C χ, sum_nonneg (fun χ _ ↦ hC χ), ?_⟩
  intro T hT S hS hx
  have ht : 0 < T := by linarith
  have hlarge (d) (hd : d ∈ S) :
      T ^ (gain R * η) ≤ ∑ χ, W χ T d := by
    obtain ⟨hq,hprime,h8,hcop,ξ,s,hs,hi,hzero⟩ := hx d hd
    apply le_trans _ (single_le_sum (f := fun χ ↦ W χ T d)
      (fun χ _ ↦ hp χ T d) (mem_univ ξ))
    apply le_trans _ (hcharge ξ T hT d h8 hcop hq s (by linarith) hi hzero)
    apply Real.rpow_le_rpow_of_exponent_le hT
    exact mul_le_mul_of_nonneg_left (by linarith) (gain_pos hR).le
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ht (gain R * η))
  rw [mul_assoc, ← Real.rpow_add ht, show 2 * (1 - u) + gain R * η = 2 + 2*e by
    dsimp [e]; ring]
  calc
    _ = ∑ _d ∈ S, T ^ (gain R * η) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ d ∈ S, ∑ χ, W χ T d := Finset.sum_le_sum hlarge
    _ = ∑ χ, ∑ d ∈ S, W χ T d := sum_comm
    _ ≤ ∑ χ, C χ * T ^ (2+2*e) := by
      refine Finset.sum_le_sum fun χ _ ↦ ?_
      apply le_trans _ (hb χ T hT)
      exact sum_le_sum_of_subset_of_nonneg hS fun d _ _ ↦ hp χ T d
    _ = _ := by rw [Finset.sum_mul]

open scoped Classical in
theorem bad_count (N : ℕ) [NeZero N] (H : ℝ) {u : ℝ} (hu : 0 < u) (hh : 2*u < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 0 < X →
    (#{d ∈ Ioc 0 X | Bad N η H d} : ℝ) ≤ C * (X:ℝ) ^ (1-u) := by
  obtain ⟨D,hD,hd⟩ := scaled_count N H hu hh
  refine ⟨D * (N:ℝ) ^ (1-u), by positivity, fun X hX ↦ ?_⟩
  let T : ℝ := √((N:ℝ)*X)
  have hn : 1 ≤ N := NeZero.one_le
  have hsq : T ^ 2 = (N:ℝ) * X := Real.sq_sqrt (by positivity)
  have hT : 1 ≤ T := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast (Nat.mul_pos (NeZero.pos N) hX : 1 ≤ N * X)
  have hf : ⌊T^2⌋₊ = N*X := by rw [hsq, ← Nat.cast_mul, floor_natCast]
  have hpow : (N:ℝ) ^ (1-u) * (X:ℝ) ^ (1-u) = T ^ (2 * (1-u)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← hsq, ← Real.rpow_natCast_mul
      (show 0 ≤ T by linarith)]
    norm_num
  rw [mul_assoc, hpow]
  apply hd T hT
  · intro d h
    obtain ⟨hd,_⟩ := mem_filter.mp h
    obtain ⟨hp,hl⟩ := mem_Ioc.mp hd
    rw [hf]
    exact mem_Ioc.mpr ⟨hp,hl.trans (Nat.le_mul_of_pos_left _ hn)⟩
  · intro d h
    obtain ⟨hd,hb⟩ := mem_filter.mp h
    refine ⟨?_,hb⟩
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp hd).2) (by positivity)

end AegisOmega.TwistBox
end
end

/- AegisSieveKernelV1 -/
section
noncomputable section
open scoped NumberTheorySymbols
namespace AegisOmega.KernelMean.Packet.Dyadic

lemma core_eq (n : ℕ) : ordCompl[2] n = coRoot n ^ 2 * oddCore n :=
  (exists_core_pair n).choose_spec.choose_spec.1

lemma coRoot_pos {n : ℕ} (hn : 0 < n) : 0 < coRoot n := by
  have hp := Nat.ordCompl_pos 2 hn.ne'
  rw [core_eq] at hp
  exact Nat.pos_of_ne_zero fun h => by simp [h] at hp

lemma core_spec {n : ℕ} (hn : 0 < n) :
    Odd (oddCore n) ∧ Squarefree (oddCore n) ∧ oddCore n ≤ n ∧ coRoot n ^ 2 ≤ n := by
  have ho : Odd (ordCompl[2] n) :=
    Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne')
  have hdiv := Nat.ordCompl_dvd n 2
  rw [core_eq] at ho hdiv
  exact ⟨(Nat.odd_mul.mp ho).2, (exists_core_pair n).choose_spec.choose_spec.2,
    Nat.le_of_dvd hn (dvd_of_mul_left_dvd hdiv),
    Nat.le_of_dvd hn (dvd_of_mul_right_dvd hdiv)⟩

def jcol (b d : ℕ) : ℝ := (J(-(d : ℤ) | b) : ℝ)

theorem core_split {n d : ℕ} [Fact d.Prime] (hd : d % 8 = 7) (hn : 0 < n) :
    symbol d n = if d ∣ coRoot n then 0 else jcol (oddCore n) d := by
  have hr := (coRoot_pos hn).ne'
  have hb := (core_spec hn).1.pos.ne'
  have hg : Int.gcd (-(d : ℤ)) (coRoot n) = 1 ↔ ¬d ∣ coRoot n := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (Fact.out : d.Prime).coprime_iff_not_dvd
  rw [symbol_z]
  change ((GqAnalytic.chiK d n : ℤ) : ℝ) = _
  rw [TwistBox.legendre_odd hd hn.ne', core_eq,
    jacobiSym.mul_right' _ (pow_ne_zero 2 hr) hb, jacobiSym.pow_right]
  by_cases h : d ∣ coRoot n
  · have hz : J(-(d : ℤ) | coRoot n) = 0 :=
      jacobiSym.eq_zero_iff.mpr ⟨hr, fun e => hg.mp e h⟩
    simp [hz, h]
  rw [ite_eq_right h, jacobiSym.sq_one (hg.mpr h), one_mul]
  rfl

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePairsV1 -/
section
open Finset
open scoped NumberTheorySymbols
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {P : Finset ℕ} {b c B : ℕ}

def validLabels (P : Finset ℕ) (B : ℕ) : Prop :=
  ∀ b ∈ P, Odd b ∧ Squarefree b ∧ b ≤ B

lemma jacobi_rate (hb : 1 ≤ B) :
    1 ≤ 2*(B:ℝ)*(1+2*Real.log B) := by
  have h : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hl := Real.log_nonneg h
  nlinarith

lemma pair_nonsquare (hb : Squarefree b) (hc : Squarefree c) (hn : b ≠ c) :
    ¬ IsSquare (b*c) :=
  fun h => hn (Nat.dvd_antisymm (hb.dvd_of_isSquare_mul h)
    (hc.dvd_of_isSquare_mul (by rwa [mul_comm])))

lemma jacobi_off (hb : Odd b) (hc : Odd c) (hn : ¬ IsSquare (b*c))
    (h₁ : b ≤ B) (h₂ : c ≤ B) (R X : ℕ) :
    |∑ n ∈ range (X+1), (amp R n)^2 * (jcol b n * jcol c n)| ≤
      (R:ℝ)^4 * (2*(B:ℝ)*(1+2*Real.log B)) := by
  have h : Odd (b*c) := hb.mul hc
  have hp := h.pos
  have hv : 1 < b*c := lt_of_le_of_ne hp
    (fun e => hn (e ▸ (show IsSquare (1:ℕ) from ⟨1,rfl⟩)))
  have hl : (1:ℝ) ≤ (↑(b*c:ℕ):ℝ) := by exact_mod_cast hp
  have hu : (↑(b*c:ℕ):ℝ) ≤ (B:ℝ)^2 := by rw [Nat.cast_mul,sq]; gcongr
  have ha := Real.log_nonneg hl
  have hg : Real.log (b*c:ℕ) ≤ 2*Real.log B := by
    apply (Real.log_le_log (lt_of_lt_of_le zero_lt_one hl) hu).trans
    rw [Real.log_pow]
    norm_num
  have hs : Real.sqrt (b*c:ℕ) ≤ B := by
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,hu⟩)
  have he (n : ℕ) : jcol b n * jcol c n = (J(-n | b*c):ℝ) := by
    rw [jcol,jcol, jacobiSym.mul_right' _ hb.pos.ne' hc.pos.ne',Int.cast_mul]
  simp only [he]
  apply (sieve_dilation (by positivity) (pv_dilation h hn)
    (by simp [jacobiSym.zero_left hv]) R X).trans
  gcongr

def jacobiColumn (R b n : ℕ) : ℝ := amp R n * jcol b n

theorem jacobi_gram (hs : validLabels P B) (R X : ℕ) :
    columnBounds P (X+1) (jacobiColumn R) (((X:ℝ)+1)*sieveMass R)
      ((R:ℝ)^4 * (2*(B:ℝ)*(1+2*Real.log B))) := by
  intro b hm c hn
  obtain ⟨h₁,h₂,h₃⟩ := hs b hm
  obtain ⟨h₄,h₅,h₆⟩ := hs c hn
  by_cases he : c=b
  · subst c
    simp only [ite_true,←sq]
    rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      _ ≤ ∑ n ∈ range (X+1), (amp R n)^2 := by
        refine sum_le_sum fun n _ => ?_
        rw [jacobiColumn,mul_pow,←sq_abs (jcol b n)]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (abs_nonneg _) (jacobi_small _ _))
      _ ≤ _ := by
        apply (amp_diag R (X+1)).trans
        rw [Nat.cast_add,Nat.cast_one]
        exact add_le_add le_rfl
          (le_mul_of_one_le_right (by positivity) (jacobi_rate (h₁.pos.trans_le h₃)))
  rw [ite_eq_right he,zero_add]
  simp only [jacobiColumn,mul_mul_mul_comm (amp R _) _ (amp R _),←sq]
  exact jacobi_off h₁ h₄ (pair_nonsquare h₂ h₅ (Ne.symm he)) h₃ h₆ R X

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveRegroupV1 -/
section
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open Finset

def jrows {ι : Type*} (I : Finset ι) (P : Finset ℕ) (a : ι → ℕ → ℂ) (d : ℕ) : ℝ :=
  ∑ i ∈ I, ‖∑ b ∈ P, a i b * (jcol b d : ℂ)‖ ^ 2

lemma oddCore_eq_self {n : ℕ} (ho : Odd n) (hs : Squarefree n) : oddCore n = n := by
  have hnd : ¬2 ∣ n := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr ho)
  have he := core_eq n
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr (.inr hnd)] at he
  have hr : coRoot n = 1 := Nat.isUnit_iff.mp (hs _ ⟨oddCore n, by rwa [← sq]⟩)
  simpa [hr] using he.symm

lemma oddCore_prime {n : ℕ} (hp : n.Prime) (h2 : n ≠ 2) : oddCore n = n :=
  oddCore_eq_self (hp.odd_of_ne_two h2) hp.squarefree

variable {ι : Type*} (I : Finset ι) (P : Finset ℕ) (a : ι → ℕ → ℂ)

lemma jrows_packets (d : ℕ) :
    jrows I (labels P) (packets P a) d =
      ∑ i ∈ I, ‖∑ n ∈ P, a i n * (jcol (oddCore n) d : ℂ)‖ ^ 2 := by
  have hm : ∀ n ∈ P, oddCore n ∈ labels P := fun _ hn => mem_image_of_mem oddCore hn
  refine sum_congr rfl fun i _ => ?_
  congr 2
  rw [← sum_fiberwise_of_maps_to hm (fun n => a i n * (jcol (oddCore n) d : ℂ))]
  refine sum_congr rfl fun b _ => ?_
  rw [packets, sum_mul]
  refine sum_congr rfl fun n hn => ?_
  rw [(mem_filter.mp hn).2]

variable {d : ℕ} [Fact d.Prime]

theorem packet_trace (hs : ∀ n ∈ P, n.Prime ∧ n ≠ 2) :
    trace I (labels P) (packets P a) = trace I P a := by
  have he (n : ℕ) (hn : n ∈ P) : oddCore n = n := oddCore_prime (hs n hn).1 (hs n hn).2
  have hl : labels P = P := by
    calc
      labels P = P.image id := image_congr fun n hn => he n hn
      _ = P := image_id
  rw [hl]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b hb => ?_
  have hf : P.filter (fun n => oddCore n = b) = P.filter (fun n => n = b) :=
    filter_congr fun n hn => by rw [he n hn]
  rw [packets, hf, filter_eq', ite_eq_left hb, sum_singleton]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveMassV1 -/
section
noncomputable section
open Finset
namespace AegisOmega.KernelMean.Packet.Dyadic

theorem sieveMass_log (R : ℕ) : Real.log ((R : ℝ) + 1) ≤ 4 * sieveMass R := by
  let f (z : ℕ × ℕ) := z.1 ^ 2 * z.2
  have hcover : Icc 1 R ⊆ (Ioo 0 (R + 1) ×ˢ sieveSet R).image f := by
    intro n hn
    obtain ⟨hn₁, hnR⟩ := mem_Icc.mp hn
    obtain ⟨a, b, ha, hb, he, hs⟩ := Nat.sq_mul_squarefree_of_pos hn₁
    have haR : a ≤ R := (Nat.le_of_dvd hn₁ (show a ∣ n by rw [← he]; exact dvd_mul_left _ _)).trans hnR
    have hbR : b ≤ R := (Nat.le_of_dvd hn₁ (show b ∣ n by
      rw [← he, pow_two, mul_assoc]
      exact dvd_mul_right _ _)).trans hnR
    exact mem_image.mpr ⟨(b, a), mem_product.mpr
      ⟨mem_Ioo.mpr ⟨hb, Nat.lt_succ_of_le hbR⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, haR⟩, hs⟩⟩, he⟩
  calc
    Real.log ((R : ℝ) + 1) ≤ ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ := by
      simpa only [Nat.cast_add, Nat.cast_one, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast] using log_add_one_le_harmonic R
    _ ≤ ∑ n ∈ (Ioo 0 (R + 1) ×ˢ sieveSet R).image f, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hcover (by intros; positivity)
    _ ≤ ∑ z ∈ Ioo 0 (R + 1) ×ˢ sieveSet R, (f z : ℝ)⁻¹ :=
      sum_image_le_of_nonneg (by intros; positivity)
    _ = (∑ b ∈ Ioo 0 (R + 1), ((b : ℝ) ^ 2)⁻¹) * sieveMass R := by
      rw [sum_product, sum_mul]
      simp only [f, Nat.cast_mul, Nat.cast_pow, mul_inv, sieveMass, mul_sum]
    _ ≤ 4 * sieveMass R := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by positivity)
      refine (sum_Ioo_inv_sq_le (α := ℝ) 0 (R + 1)).trans ?_
      norm_num

end AegisOmega.KernelMean.Packet.Dyadic
end
end
