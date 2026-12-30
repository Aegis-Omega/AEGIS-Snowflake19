/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Density

/-! Prime supply and arithmetic windows. -/

@[expose] public section

/- AegisClassTailV1 -/
section
set_option maxHeartbeats 345000
noncomputable section
namespace AegisOmega.ClassSupply
open Finset Filter Topology DirichletCharacter
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def pv (q : ℕ) : ℝ := 2 * √q * (1 + Real.log q) + 1

omit [NeZero q] in
lemma rangeIoc {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ k ∈ range (n+1), f k = (∑ k ∈ Ioc 0 n, f k) + f 0 := by
  rw [sum_Ioc_add_eq_sum_Icc (Nat.zero_le n)]
  congr 1
  ext k
  simp

lemma pv_pos : 0 < pv q := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  unfold pv
  have := Real.log_nonneg h
  positivity

lemma bounded (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ range (n+1), χ k‖ ≤ pv q := by
  rw [rangeIoc (fun k => χ k)]
  exact (norm_add_le _ _).trans (add_le_add (Twist.polya_vinogradov hχ n) (χ.norm_le_one _))

lemma by_parts {B : ℝ} (hC : 0 < B) (g : ℕ → ℂ)
    (gB : ∀ i : ℕ, ‖∑ k ∈ range (i+1), g k‖ ≤ B) (w : ℕ → ℝ) {m : ℕ}
    (h₀ : ∀ i, m < i → 0 ≤ w i)
    (hm : ∀ i j, m < i → i ≤ j → w j ≤ w i) (n : ℕ) :
    ‖∑ i ∈ Ioc m n, w i • g i‖ ≤ 2 * B * w (m+1) := by
  have hw := h₀ (m+1) (by omega)
  rcases le_or_gt n m with hn|hn
  · rw [Ioc_eq_empty_of_le hn,sum_empty,norm_zero]
    positivity
  rw [sum_Ioc_by_parts w g hn]
  refine (norm_sub_le _ _).trans ?_
  have chunk (i j : ℕ) (hi : m < i) :
      ‖w i • ∑ k ∈ range (j+1), g k‖ ≤ w i * B := by
    rw [norm_smul, Real.norm_of_nonneg (h₀ i hi)]
    exact mul_le_mul_of_nonneg_left (gB j) (h₀ i hi)
  have e : Ioc m (n-1) = Ico (m+1) n := by
    ext; simp; omega
  have comp : ‖∑ i ∈ Ioc m (n-1), (w (i+1) - w i) • ∑ k ∈ range (i+1), g k‖ ≤
      (w (m+1) - w n) * B := by
    rw [e]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ Ico (m+1) n, (-(w (i+1) - w i)) * B := by
        refine sum_le_sum fun i hi => ?_
        have ht := sub_nonpos.mpr (hm i (i+1) (mem_Ico.mp hi).1 (Nat.le_succ _))
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos ht]
        exact mul_le_mul_of_nonneg_left (gB i) (neg_nonneg.mpr ht)
      _ = _ := by
        rw [← sum_mul, sum_neg_distrib, sum_Ico_sub w hn, neg_sub]
  have hn' := chunk n n hn
  have hm' := chunk (m+1) m (Nat.lt_succ_self _)
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add hn' hm')) comp).trans_eq ?_
  ring

def partialL (χ : DirichletCharacter ℂ q) (n : ℕ) (s : ℝ) :=
  ∑ i ∈ Ioc 0 n, ((i:ℝ)^s)⁻¹ • (χ i : ℂ)

lemma conv (χ : DirichletCharacter ℂ q) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun n => partialL χ n s) atTop (𝓝 (χ.LFunction s)) := by
  have hr : 1 < (s:ℂ).re := hs
  rw [LFunction_eq_LSeries χ hr]
  have h := (LSeriesSummable_of_one_lt_re χ hr).hasSum.tendsto_sum_nat
  apply (h.comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with n
  simp only [Function.comp_apply, rangeIoc, LSeries.term_zero, add_zero,partialL]
  refine sum_congr rfl fun i hi => ?_
  rw [LSeries.term_of_ne_zero (mem_Ioc.mp hi).1.ne', Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm]

lemma truncated (hχ : χ ≠ 1) (m : ℕ) {s : ℝ} (hs : 1 < s) :
    ‖χ.LFunction s - partialL χ m s‖ ≤ 2 * pv q * ((m:ℝ)+1)⁻¹ := by
  apply le_of_tendsto ((conv χ hs).sub_const (partialL χ m s)).norm
  filter_upwards [eventually_ge_atTop m] with n hn
  have eq : partialL χ n s - partialL χ m s =
      ∑ i ∈ Ioc m n, ((i:ℝ)^s)⁻¹ • (χ i : ℂ) := by
    unfold partialL
    rw [← sum_Ioc_consecutive _ (Nat.zero_le m) hn,add_sub_cancel_left]
  rw [eq]
  refine (by_parts pv_pos (fun i => χ i) (bounded hχ) (fun i => ((i:ℝ)^s)⁻¹) (m:=m) (fun _ _ => by positivity) ?_ n).trans ?_
  · intro i j hi h
    have hi0 : 0 < i := by omega
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h)
      (by linarith))
  · have := pv_pos (q:=q)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    exact inv_anti₀ (by positivity) (Real.self_le_rpow_of_one_le (by simp) hs.le)

lemma at_one (hχ : χ ≠ 1) (m : ℕ) :
    ‖χ.LFunction 1 - ∑ i ∈ Ioc 0 m, χ i / (i:ℂ)‖ ≤ 2 * pv q / ((m:ℝ)+1) := by
  have hL : Tendsto (fun s : ℝ => χ.LFunction s) (𝓝[>] 1) (𝓝 (χ.LFunction 1)) := by
    have h := (differentiableAt_LFunction χ 1 (.inr hχ)).continuousAt
    exact h.tendsto.comp (by simpa using
      (Complex.continuous_ofReal.continuousWithinAt (s:=Set.Ioi 1) (x:=(1:ℝ))).tendsto)
  have hP : Tendsto (partialL χ m) (𝓝[>] 1) (𝓝 (∑ i ∈ Ioc 0 m, χ i / (i:ℂ))) := by
    unfold partialL
    apply tendsto_finsetSum
    intro i hi
    have hi' := (mem_Ioc.mp hi).1
    have h : ContinuousAt (fun s : ℝ => ((i:ℝ)^s)⁻¹ • (χ i:ℂ)) 1 := by
      fun_prop (disch := positivity)
    simpa only [Real.rpow_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_eq_div] using h.continuousWithinAt (s:=Set.Ioi 1) |>.tendsto
  rw [div_eq_mul_inv]
  exact le_of_tendsto (hL.sub hP).norm (eventually_nhdsWithin_of_forall fun s hs =>
    truncated hχ m hs)

end AegisOmega.ClassSupply
end
end

/- AegisClassConvolutionV1 -/
section
set_option maxHeartbeats 1300000
noncomputable section
namespace AegisOmega.ClassSupply
open Finset Filter Topology DirichletCharacter ArithmeticFunction
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def chiH (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 X, χ n / (n:ℂ)

def wsum (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ d ∈ Ioc 0 X, χ d * (vonMangoldt d : ℂ) / d

def lsum (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 X, (Real.log n / (n:ℝ)) • (χ n : ℂ)

omit [NeZero q] in
theorem convolve (χ : DirichletCharacter ℂ q) (X : ℕ) :
    lsum χ X = ∑ d ∈ Ioc 0 X, χ d * (vonMangoldt d:ℂ) / d * chiH χ (X/d) := by
  have divs (n : ℕ) (hn : n ∈ Ioc 0 X) : n.divisors = (Ioc 0 X).filter (· ∣ n) := by
    have h := mem_Ioc.mp hn
    ext d
    simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
    exact ⟨fun ⟨ha,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos ha h.1, (Nat.le_of_dvd h.1 ha).trans h.2⟩,ha⟩,
      fun ⟨_,ha⟩ => ⟨ha,h.1.ne'⟩⟩
  calc
    _ = ∑ n ∈ Ioc 0 X, ∑ d ∈ Ioc 0 X, if d ∣ n then (vonMangoldt d:ℂ) * (χ n / n) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter, ← divs n hn, ← sum_mul, ← Complex.ofReal_sum, vonMangoldt_sum,
        Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, Twist.sum_filter_dvd_eq (mem_Ioc.mp hd).1, chiH, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [Nat.cast_mul,map_mul,div_eq_mul_inv,mul_inv_rev]
      ring

lemma lsum_bound (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ‖lsum χ X‖ ≤ C := by
  let w (n : ℕ) := Real.log n / n
  have hp := pv_pos (q:=q)
  have hw (i : ℕ) (hi : 2 < i) : 0 ≤ w i :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ i by omega))) (by positivity)
  have ha (i j : ℕ) (hi : 2 < i) (hj : i ≤ j) : w j ≤ w i := by
    have h₁ : Real.exp 1 ≤ (i:ℝ) := Real.exp_one_lt_d9.le.trans (by
      have h₃ : (3:ℝ) ≤ i := by exact_mod_cast hi
      linarith)
    have h₂ : (i:ℝ) ≤ j := by exact_mod_cast hj
    exact Real.log_div_self_antitoneOn h₁ (h₁.trans h₂) h₂
  let C := ∑ k ∈ range 3, ‖lsum χ k‖
  have hc : 0 ≤ C := sum_nonneg (fun _ _ => norm_nonneg _)
  have hC (k : ℕ) (hk : k ≤ 2) : ‖lsum χ k‖ ≤ C :=
    single_le_sum (f:=fun n => ‖lsum χ n‖) (fun _ _ => norm_nonneg _) (mem_range.mpr (by omega))
  have := hw 3 (by norm_num)
  refine ⟨C+2*pv q*w 3, by positivity,fun X => ?_⟩
  rcases le_or_gt X 2 with ht|ht
  · exact (hC _ ht).trans (le_add_of_nonneg_right (by positivity))
  unfold lsum
  rw [← sum_Ioc_consecutive _ (Nat.zero_le 2) ht.le]
  exact (norm_add_le _ _).trans (add_le_add (hC 2 le_rfl)
    (by_parts hp (fun i => χ i) (bounded hχ) w hw ha X))

def chev : ℝ := Real.log 4 + 4

lemma mass (X : ℕ) : ∑ d ∈ Ioc 0 X, vonMangoldt d ≤ chev * X := by
  simpa only [Chebyshev.psi,Nat.floor_natCast,chev] using
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) X)

lemma local_error (hχ : χ ≠ 1) {d X : ℕ} (hd : d ∈ Ioc 0 X) :
    ‖χ d * (vonMangoldt d:ℂ) / d * (χ.LFunction 1 - chiH χ (X/d))‖ ≤
      vonMangoldt d * (2 * pv q / X) := by
  obtain ⟨h0,h1⟩ := mem_Ioc.mp hd
  have hp := pv_pos (q:=q)
  have hΛ := vonMangoldt_nonneg (n:=d)
  have hx : 0 < X := h0.trans_le h1
  have hd' : (0:ℝ) < d := by positivity
  have hf : (X:ℝ) / d < ((X/d:ℕ):ℝ) + 1 := by
    simpa [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((X:ℝ) / d)
  rw [norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hΛ,
    Complex.norm_natCast]
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (χ.norm_le_one _) hΛ) hd'.le)
    (at_one hχ (X/d)) (norm_nonneg _) (by positivity)).trans ?_
  rw [one_mul, div_mul_div_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by rw [mul_comm]; exact ((div_lt_iff₀ hd').mp hf).le)

theorem nonprincipal (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ‖wsum χ X‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := lsum_bound hχ
  have hp := pv_pos (q:=q)
  have hl := norm_pos_iff.mpr (LFunction_apply_one_ne_zero hχ)
  have hc : 0 ≤ chev := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  refine ⟨(C+chev*(2*pv q))/‖χ.LFunction 1‖,by positivity, fun X => ?_⟩
  rw [le_div_iff₀ hl,← norm_mul]
  rcases X.eq_zero_or_pos with rfl|hx
  · simpa [wsum] using (show 0 ≤ C+chev*(2*pv q) by positivity)
  calc
    _ ≤ ‖lsum χ X‖ + ‖wsum χ X * χ.LFunction 1 - lsum χ X‖ := by
      simpa only [add_sub_cancel] using norm_add_le (lsum χ X) (wsum χ X * χ.LFunction 1 - lsum χ X)
    _ ≤ _ := by
      refine add_le_add (h X) ?_
      rw [wsum,sum_mul,convolve,← sum_sub_distrib]
      simp_rw [← mul_sub]
      apply (norm_sum_le _ _).trans
      apply (sum_le_sum (fun d hd => local_error hχ hd)).trans
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (mass X) (by positivity)).trans_eq (by
        have : (X:ℝ) ≠ 0 := by positivity
        field_simp)

end AegisOmega.ClassSupply
end
end

/- AegisClassMertensV1 -/
section
set_option maxHeartbeats 1000000
noncomputable section
namespace AegisOmega.ClassSupply
open Finset ArithmeticFunction

def full (X : ℕ) := ∑ n ∈ Ioc 0 X, vonMangoldt n / n

lemma logprod (X : ℕ) :
    ∑ n ∈ Ioc 0 X, Real.log n = Real.log X.factorial := by
  induction X with
  | zero => simp
  | succ x ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity), add_comm]

lemma floors (X : ℕ) :
    ∑ n ∈ Ioc 0 X, vonMangoldt n * ((X / n : ℕ) : ℝ) =
      ∑ n ∈ Ioc 0 X, Real.log n := by
  rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  simp [log_apply]

theorem first (X : ℕ) (hx : 0 < X) :
    Real.log X - 1 ≤ full X ∧ full X ≤ Real.log X + chev := by
  have hx' : (0:ℝ) < X := by positivity
  have e : (X:ℝ) * full X = ∑ n ∈ Ioc 0 X, vonMangoldt n * ((X:ℝ) / n) := by
    unfold full
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  constructor
  · apply le_of_mul_le_mul_left _ hx'
    rw [e,mul_sub, mul_one]
    have hl := Stirling.le_log_factorial_stirling hx.ne'
    have ha := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
    have hb := Real.log_nonneg (show (1:ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    calc
      _ ≤ Real.log X.factorial := by linarith
      _ = _ := (logprod X).symm
      _ = _ := (floors X).symm
      _ ≤ _ := by
        refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
        simpa [Nat.floor_div_eq_div] using Nat.floor_le (by positivity : 0 ≤ (X:ℝ) / n)
  apply le_of_mul_le_mul_left _ hx'
  rw [e,mul_add]
  calc
    _ ≤ ∑ n ∈ Ioc 0 X, vonMangoldt n * (((X/n:ℕ):ℝ)+1) := by
      refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
      simpa [Nat.floor_div_eq_div] using (Nat.lt_floor_add_one ((X:ℝ)/n)).le
    _ = (∑ n ∈ Ioc 0 X, Real.log n) + ∑ n ∈ Ioc 0 X, vonMangoldt n := by
      simp_rw [mul_add,mul_one,sum_add_distrib, floors]
    _ ≤ _ := by
      refine add_le_add ?_ ((mass X).trans_eq (mul_comm _ _))
      have h : ∑ n ∈ Ioc 0 X, Real.log n ≤ ∑ _n ∈ Ioc 0 X, Real.log X := by
        refine sum_le_sum fun n hn => Real.log_le_log ?_ ?_
        · exact_mod_cast (mem_Ioc.mp hn).1
        · exact_mod_cast (mem_Ioc.mp hn).2
      simpa using h

def powers (n : ℕ) : ℝ := (if n.Prime then 0 else vonMangoldt n) / n

lemma powers_summable : Summable powers := by
  refine (vonMangoldt.summable_residueClass_non_primes_div (0:ZMod 1)).congr fun n => ?_
  simp only [powers,vonMangoldt.residueClass, Set.indicator_apply,Set.mem_ofPred_eq,
    Subsingleton.elim (n : ZMod 1) 0, ite_true]

lemma powers_pos (n : ℕ) : 0 ≤ powers n := by
  unfold powers
  split_ifs
  · simp
  · exact div_nonneg vonMangoldt_nonneg (by positivity)

def powerLoss := ∑' n, powers n

lemma loss_nonneg : 0 ≤ powerLoss := tsum_nonneg powers_pos

lemma loss (s : Finset ℕ) : ∑ n ∈ s, powers n ≤ powerLoss :=
  powers_summable.sum_le_tsum s (fun n _ => powers_pos n)

end AegisOmega.ClassSupply
end
end

/- AegisClassProgressionV1 -/
section
set_option maxHeartbeats 1200000
noncomputable section
namespace AegisOmega.ClassSupply
open Finset DirichletCharacter ArithmeticFunction
open scoped Classical
variable {q : ℕ} [NeZero q] {a : ZMod q} {Y X : ℕ}

def progress (a : ZMod q) (Y X : ℕ) : Finset ℕ :=
  (Ioc Y X).filter fun p => p.Prime ∧ (p : ZMod q) = a

def pr (a : ZMod q) (Y X : ℕ) : ℝ :=
  ∑ p ∈ progress a Y X, vonMangoldt p / p

def packet (χ : DirichletCharacter ℂ q) (Y X : ℕ) : ℂ :=
  ∑ n ∈ Ioc Y X, χ n * (vonMangoldt n:ℂ) / n

def allMass (a : ZMod q) (Y X : ℕ) : ℝ :=
  ∑ n ∈ Ioc Y X, vonMangoldt.residueClass a n / n

omit [NeZero q] in
lemma le_all (a : ZMod q) (Y X : ℕ) : allMass a Y X ≤ pr a Y X + powerLoss := by
  rw [pr,progress,sum_filter]
  apply le_trans _ (add_le_add le_rfl (loss (Ioc Y X)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  by_cases hn : n.Prime
  · by_cases hn' : (n : ZMod q) = a <;>
      simp [powers, hn, hn', vonMangoldt.residueClass, Set.indicator]
  · simp only [hn, false_and, ite_false, zero_add, powers]
    exact div_le_div_of_nonneg_right (vonMangoldt.residueClass_le a n) (by positivity)

lemma main_bound (hy : q ≤ Y) (hx : Y ≤ X) :
    full X - full Y ≤ (packet (1 : DirichletCharacter ℂ q) Y X).re + powerLoss := by
  rw [full,full, ← sum_Ioc_consecutive _ (Nat.zero_le Y) hx, add_sub_cancel_left,
    packet,Complex.re_sum]
  apply le_trans _ (add_le_add le_rfl (loss (Ioc Y X)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hq : q < n := hy.trans_lt (mem_Ioc.mp hn).1
  by_cases ht : IsUnit (n:ZMod q)
  · rw [MulChar.one_apply ht,one_mul,←Complex.ofReal_natCast,←Complex.ofReal_div,Complex.ofReal_re]
    exact le_add_of_nonneg_right (powers_pos _)
  have hnp : ¬n.Prime := by
    intro hp
    apply ht
    exact (ZMod.isUnit_iff_coprime _ _).mpr <| hp.coprime_iff_not_dvd.mpr
      (fun hd => hq.not_ge (Nat.le_of_dvd (NeZero.pos q) hd))
  simp [MulChar.map_nonunit _ ht, powers,hnp]

lemma fourier (ha : IsUnit a) (Y X : ℕ) :
    (q.totient : ℂ) * (allMass a Y X : ℂ) =
    ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * packet χ Y X := by
  simp only [allMass,packet,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_natCast,mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun n _ => ?_
  rw [vonMangoldt.residueClass_apply ha, ← mul_div_assoc, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'),
    one_mul,sum_div]
  exact sum_congr rfl fun χ _ => by ring

theorem discrepancy (ha : IsUnit a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y X : ℕ, q ≤ Y → Y ≤ X →
      full X - full Y ≤ (q.totient : ℝ) * pr a Y X + B := by
  have hb : ∀ χ : DirichletCharacter ℂ q, ∃ C : ℝ, 0 ≤ C ∧
      (χ ≠ 1 → ∀ n : ℕ, ‖wsum χ n‖ ≤ C) := by
    intro χ
    by_cases e : χ = 1
    · exact ⟨0, le_rfl, fun h => (h e).elim⟩
    obtain ⟨C,hC,h⟩ := nonprincipal e
    exact ⟨C,hC,fun _ => h⟩
  choose C hC hc using hb
  let S := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have hp : 0 ≤ ∑ χ ∈ S, 2*C χ := sum_nonneg fun χ _ => mul_nonneg (by norm_num) (hC χ)
  have hl := loss_nonneg
  refine ⟨(q.totient:ℝ)*powerLoss + powerLoss + ∑ χ ∈ S, 2*C χ, by positivity,
    fun Y X hy hx => ?_⟩
  let F (χ : DirichletCharacter ℂ q) := χ a⁻¹ * packet χ Y X
  have hh : ‖∑ χ ∈ S, F χ‖ ≤ ∑ χ ∈ S, 2*C χ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
    have hu := hc χ (mem_erase.mp hχ).1
    have e : packet χ Y X = wsum χ X - wsum χ Y := by
      rw [packet,wsum,wsum,← sum_Ioc_consecutive _ (Nat.zero_le Y) hx,add_sub_cancel_left]
    unfold F
    rw [norm_mul,e]
    apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hu X) (hu Y))
  have he := fourier ha Y X
  change _ = ∑ χ, F χ at he
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q))] at he
  have he' := congrArg Complex.re he
  change _ = (F 1 + ∑ χ ∈ S, F χ).re at he'
  have hunit : IsUnit a⁻¹ := isUnit_iff_exists_inv.mpr ⟨a, ZMod.inv_mul_of_unit a ha⟩
  have ef : F 1 = packet (1 : DirichletCharacter ℂ q) Y X := by simp only [F,MulChar.one_apply hunit,one_mul]
  rw [ef,Complex.add_re,←Complex.ofReal_natCast,←Complex.ofReal_mul,Complex.ofReal_re] at he'
  have hr := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hh)
  linarith only [main_bound hy hx, hr, he', mul_le_mul_of_nonneg_left
    (le_all a Y X) (Nat.cast_nonneg (α:=ℝ) q.totient)]

theorem mertens_lower (ha : IsUnit a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y X : ℕ, q ≤ Y → Y ≤ X →
      Real.log X - Real.log Y ≤ (q.totient : ℝ) * pr a Y X + B := by
  obtain ⟨C,hC,h⟩ := discrepancy ha
  have : 0 ≤ chev := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  refine ⟨C+1+chev, by positivity, fun Y X hy hx => ?_⟩
  have py := (NeZero.pos q).trans_le hy
  linarith only [h Y X hy hx,(first X (py.trans_le hx)).1,(first Y py).2]

end AegisOmega.ClassSupply
end
end

/- AegisClassSupplyV1 -/
section
set_option maxHeartbeats 1100000
noncomputable section
namespace AegisOmega.ClassSupply
open Finset Filter ArithmeticFunction
open scoped Classical
variable {q : ℕ} [NeZero q] {a : ZMod q}

theorem supply (ha : IsUnit a) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ U : ℕ, q ≤ U → K ≤ U →
      ((U^4:ℕ):ℝ) ≤ (progress a U (U^4)).card * (K * Real.log (U^4:ℕ)) := by
  obtain ⟨B,_,h⟩ := mertens_lower ha
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp (B+q.totient))
  have hk : 0 < K := by exact_mod_cast (Real.exp_pos _).trans hK
  have hkl := (Real.lt_log_iff_exp_lt (by positivity : 0 < (K:ℝ))).mpr hK
  refine ⟨K,hk,fun U hq hu => ?_⟩
  let X := U^4
  let Y := X/K
  have hU := (NeZero.pos q).trans_le hq
  have hy : U ≤ Y := by
    rw [show Y = X/K from rfl, Nat.le_div_iff_mul_le hk]
    exact (Nat.mul_le_mul_left U hu).trans
      (by rw [← sq];exact Nat.pow_le_pow_right hU (by norm_num : 2 ≤ 4))
  have hx : Y ≤ X := Nat.div_le_self _ _
  have hp : 0 < (Y:ℝ) := by exact_mod_cast hU.trans_le hy
  have hlog : Real.log K + Real.log Y ≤ Real.log X := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_div_le X K)
  have hm : 1 ≤ pr a Y X := by
    have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    apply le_of_mul_le_mul_left _ hφ
    linarith only [h Y X (hq.trans hy) hx,hlog,hkl]
  have hX : (0:ℝ) < X := hp.trans_le (by exact_mod_cast hx)
  have hL : 0 ≤ Real.log X := Real.log_nonneg
    (by exact_mod_cast (hU.trans_le (hy.trans hx)))
  have sub : progress a Y X ⊆ progress a U X := by
    intro p h₁
    obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy.trans_lt (mem_Ioc.mp h₂).1, (mem_Ioc.mp h₂).2⟩,h₃⟩
  calc
    (X:ℝ) ≤ (X:ℝ) * pr a Y X := le_mul_of_one_le_right hX.le hm
    _ ≤ ∑ _ ∈ progress a Y X, (K:ℝ) * Real.log X := by
      rw [pr,mul_sum]
      refine sum_le_sum fun p hP => ?_
      obtain ⟨ht,hpr,_⟩ := mem_filter.mp hP
      obtain ⟨hl,hr⟩ := mem_Ioc.mp ht
      have hq' : (X:ℝ) / p ≤ K := by
        rw [div_le_iff₀ (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
        exact_mod_cast (show X ≤ K * p by
          rw [Nat.mul_comm]; exact ((Nat.div_lt_iff_lt_mul hk).mp hl).le)
      rw [vonMangoldt_apply_prime hpr, ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul hq' (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hr))
        (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (by positivity)
    _ ≤ (progress a U X).card * ((K:ℝ) * Real.log X) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)

theorem dominates (ha : IsUnit a) {u : ℝ} (hu : 0 < u) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ U : ℕ in atTop, 2 * (C * ((U^4:ℕ):ℝ) ^ (1-u)) <
        ((progress a U (U^4)).card:ℝ) := by
  obtain ⟨K,hk,h⟩ := supply ha
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  let A := (2*C+1)*K
  have hA : 0 < A := by unfold A; positivity
  have ht : Tendsto (fun U : ℕ => ((U^4:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0))
  have hl := ht.eventually ((isLittleO_log_rpow_atTop hu).bound
    (show 0 < 1 / A from by positivity))
  filter_upwards [hl,eventually_ge_atTop q,eventually_ge_atTop K,eventually_ge_atTop 2]
    with U hL hq hK h₀
  let x := ((U^4:ℕ):ℝ)
  have hx : 1 < x := by
    unfold x
    exact_mod_cast one_lt_pow₀ (show 1 < U from h₀) (by decide : (4:ℕ) ≠ 0)
  have hx₀ := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  change ‖Real.log x‖ ≤ 1 / A * ‖x^u‖ at hL
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity), one_div,
    ← div_eq_inv_mul, le_div_iff₀ hA] at hL
  have hsmall : 2 * C * (K * Real.log x) < x ^ u := by
    have hh := mul_lt_mul_of_pos_right (show 2*C < 2*C+1 by linarith)
      (mul_pos hk' hlog)
    exact hh.trans_le (le_trans (le_of_eq (by unfold A;ring)) hL)
  apply lt_of_mul_lt_mul_right _ (mul_pos hk' hlog).le
  apply lt_of_lt_of_le _ (h U hq hK)
  change 2 * (C * x^(1-u)) * (K * Real.log x) < x
  calc
    _ = x^(1-u) * (2*C*(K*Real.log x)) := by ring
    _ < x^(1-u) * x^u := mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = x := by rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]

end AegisOmega.ClassSupply
end
end

/- AegisPureBoxV1 -/
section
set_option maxHeartbeats 1400000
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open Finset Filter ClassSupply TwistBox GqAnalytic
open scoped Classical
variable {U N : ℕ} [NeZero N] {P D : Finset ℕ} {a : ZMod N}
    {ι : Type*} (J : Finset ι) (w : ι → ℕ → ℂ)

def safe (a : ZMod N) (η H : ℝ) (U : ℕ) :=
  progress a U (U^4) \ ((Ioc 0 (U^4)).filter (Bad N η H))

lemma reservoir (ha : IsUnit a) {η : ℝ} (hη : 0 < η) (H : ℝ) :
    ∀ᶠ U : ℕ in atTop, 0 < (progress a U (U^4)).card ∧
      (progress a U (U^4)).card < 2 * (safe a η H U).card := by
  obtain ⟨C,hC,h⟩ := bad_count N H (show 0 < η/4 by positivity) (by linarith : 2*(η/4) < η)
  filter_upwards [dominates ha (show 0 < η/4 by positivity) hC,
    eventually_gt_atTop (0:ℕ)] with U hv hu
  let F := (Ioc 0 (U^4)).filter (Bad N η H)
  have e : 2 * F.card < (progress a U (U^4)).card := by
    exact_mod_cast (mul_le_mul_of_nonneg_left (h (U^4) (by positivity))
      (show (0:ℝ) ≤ 2 by norm_num)).trans_lt hv
  have hc : (progress a U (U^4)).card ≤ (safe a η H U).card + F.card :=
    card_le_card_sdiff_add_card
  omega

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisDiscreteZLV1 -/
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
namespace AegisOmega.DiscreteZL
noncomputable section
open Finset

lemma prefix_zero (f : ℕ → ℝ) : pref f 0 = 0 := by simp [pref]

lemma prefix_succ (f : ℕ → ℝ) (n : ℕ) : pref f (n+1) = pref f n + f (n+1) := by
  rw [pref,sum_Ioc_succ_top (Nat.zero_le n),pref]

end
end AegisOmega.DiscreteZL
namespace AegisOmega.DiscreteZL
open Complex Filter
open scoped Topology
noncomputable section
end
end AegisOmega.DiscreteZL
namespace AegisOmega.DiscreteZL
open Complex Finset Filter
open scoped Topology
noncomputable section
variable {l : ℕ} {a : ℕ → ℝ}
end
end AegisOmega.DiscreteZL
namespace AegisOmega.DiscreteZL
noncomputable section
open Complex
end
end AegisOmega.DiscreteZL
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

lemma area_formula (a : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    area a c n = (n+1:ℝ) * harmonicMass a n - pref a n - n*c := by
  induction n with
  | zero => simp [area,harmonicMass,prefix_zero]
  | succ n ih =>
    have hh : harmonicMass a (n+1) = harmonicMass a n + a (n+1)/↑(n+1:ℕ) := prefix_succ _ _
    rw [area,prefix_succ,← area,ih,slope,ite_eq_right (by omega),hh,prefix_succ]
    push_cast
    field_simp
    ring

open Complex
end
end AegisOmega.DiscreteZL.Lift
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section
open Complex Topology
end
end AegisOmega.DiscreteZL.Lift
end

/- AegisLandauZLShimV1 -/
section
noncomputable section
open Complex Filter Topology Finset ArithmeticFunction
open scoped Nat
namespace AegisOmega.ZLShim
open AegisOmega.GqAnalytic
section Entire
variable {N : ℕ} [NeZero N]
end Entire
section Weight

theorem sum_vonMangoldt_div_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, vonMangoldt n / n ≤ 2 * Real.log N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hfloor (n : ℕ) (hn : n ∈ Ioc 0 N) : (N : ℝ) / n ≤ 2 * ((N / n : ℕ) : ℝ) := by
    obtain ⟨h0, h1⟩ := mem_Ioc.1 hn
    have h_one : (1 : ℝ) ≤ ((N / n : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos h1 h0
    have h_lt : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
      simpa [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((N : ℝ) / n)
    linarith
  have hchev : ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N / n : ℕ) : ℝ) =
      ∑ n ∈ Ioc 0 N, Real.log n := by
    rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
    simp [log_apply]
  have hlog : ∑ n ∈ Ioc 0 N, Real.log n ≤ N * Real.log N := by
    calc ∑ n ∈ Ioc 0 N, Real.log n ≤ ∑ _n ∈ Ioc 0 N, Real.log N := by
          refine sum_le_sum fun n hn => Real.log_le_log ?_ ?_
          · exact_mod_cast (mem_Ioc.1 hn).1
          · exact_mod_cast (mem_Ioc.1 hn).2
      _ = N * Real.log N := by simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine le_of_mul_le_mul_left ?_ hNpos
  calc (N : ℝ) * ∑ n ∈ Ioc 0 N, vonMangoldt n / n
      = ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N : ℝ) / n) := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ => by ring
    _ ≤ ∑ n ∈ Ioc 0 N, vonMangoldt n * (2 * ((N / n : ℕ) : ℝ)) :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hfloor n hn) vonMangoldt_nonneg
    _ = 2 * ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N / n : ℕ) : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ => by ring
    _ ≤ N * (2 * Real.log N) := by
        rw [hchev]
        linarith

end Weight
section Mean
variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]
end Mean
end AegisOmega.ZLShim
end
end

/- AegisMeshZLV1 -/
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
namespace AegisOmega.DiscreteZL
noncomputable section
end
end AegisOmega.DiscreteZL
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section
end
end AegisOmega.DiscreteZL.Lift
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section
end
end AegisOmega.DiscreteZL.Lift
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section
open AegisOmega.GqAnalytic AegisOmega.ZLShim Complex

lemma residue_class {d : ℕ} (hd : d % 18480 = 9239) :
    d % 8 = 7 ∧ Nat.Coprime 18480 d := by
  refine ⟨by omega,?_⟩
  change Nat.gcd 18480 d = 1
  rw [Nat.gcd_rec,hd]
  decide

lemma in_class {d : ℕ} (h : (d:ZMod 18480) = (↑(9239:ℕ):ZMod 18480)) :
    d % 18480 = 9239 := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  exact h

end
end AegisOmega.DiscreteZL.Lift
end

/- AegisPure9239V1 -/
section
set_option maxHeartbeats 1000000
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open Finset Filter GqAnalytic DiscreteZL.Lift

theorem correct_pool (U : ℕ) :
    ClassSupply.progress ((9239:ℕ):ZMod 18480) U (U^4) = classPool U := by
  ext d
  simp only [classPool, ClassSupply.progress, mem_filter, ZMod.natCast_eq_natCast_iff']

theorem lower :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ U : ℕ, 18480 ≤ U → K ≤ U →
      ((U^4:ℕ):ℝ) ≤ (classPool U).card * (K * Real.log (U^4:ℕ)) := by
  have h : IsUnit ((9239:ℕ):ZMod 18480) := (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
  simpa only [correct_pool] using ClassSupply.supply h

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisBaguaLevelsV1 -/
section
open DirichletCharacter Filter Finset
open AegisOmega.GqAnalytic AegisOmega.DiscreteZL.Lift
open AegisOmega.KernelMean.Packet.Dyadic
noncomputable section
namespace AegisOmega.Bagua
variable {d M N : ℕ} [Fact d.Prime] [NeZero N] [NeZero M]

lemma divisors_free (hd : d ≠ 2) (hc : N.Coprime d) (hm : M ∣ N) {s : ℂ}
    (h : twistFree d N s) : twistFree d M s := by
  intro ψ hz
  have hn := quadTwist_ne_one d hd (hc.of_dvd_left hm) ψ
  have hl : quadTwist (ψ.changeLevel hm) d =
      changeLevel (Nat.mul_dvd_mul_right hm d) (quadTwist ψ d) := by
    simp [quadTwist, ← changeLevel_trans]
  apply h (ψ.changeLevel hm)
  rw [entL, ite_eq_right hn] at hz
  rw [entL, ite_eq_right (quadTwist_ne_one d hd hc _), hl,
    LFunction_changeLevel _ _ (.inl hn), hz, zero_mul]

end AegisOmega.Bagua
end
end

/- AegisSieveCostV1 -/
section
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic

def pvRate (B : ℕ) : ℝ := 2*(B:ℝ)*(1+2*Real.log B)

def pvBudget (C X B R : ℕ) : ℝ :=
  ((X:ℝ)+1)*sieveMass R + C * ((R:ℝ)^4 * pvRate B)

private lemma log_sqrt_mass {t : ℕ} (ht : 1 ≤ t) :
    Real.log (t:ℝ) ≤ 8 * sieveMass t.sqrt := by
  have hs : (t:ℝ) ≤ ((t.sqrt:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' t).le
  apply (Real.log_le_log (by exact_mod_cast ht) hs).trans
  rw [Real.log_pow, Nat.cast_ofNat]
  linarith only [sieveMass_log t.sqrt]

lemma scale_log {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    Real.log (((t^k)^4:ℕ):ℝ) ≤ (32*(k:ℝ)) * sieveMass (Nat.sqrt t) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (log_sqrt_mass ht) hk'.le]

theorem cost_bound {t k C : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hc : C ≤ t^(2*k-1)) :
    pvBudget C ((t^k)^4) (t^(2*k-1)) (Nat.sqrt t) ≤
      (5+64*(k:ℝ)) * (((t^k)^4:ℕ):ℝ) * sieveMass (Nat.sqrt t) := by
  let B := t^(2*k-1)
  let X := (t^k)^4
  let R := t.sqrt
  have hR : R^4 ≤ t^2 := by
    rw [show 4 = 2*2 from rfl, pow_mul]
    exact Nat.pow_le_pow_left (Nat.sqrt_le' t) 2
  have hprod : C * R^4 * B ≤ X := by
    calc
      _ ≤ B * t^2 * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hR)
      _ = X := by
        unfold B X
        rw [← pow_add, ← pow_add, ← pow_mul]
        congr 1
        omega
  have hprod' : (C:ℝ) * (R:ℝ)^4 * (B:ℝ) ≤ (X:ℝ) := by exact_mod_cast hprod
  have hM : 1 ≤ sieveMass R := mass_ge (Nat.le_sqrt'.mpr (by simpa using ht))
  have hM₀ : 0 ≤ sieveMass R := zero_le_one.trans hM
  have hX : (1:ℝ) ≤ X := by
    exact_mod_cast (show 1 ≤ X from one_le_pow₀ (one_le_pow₀ ht))
  have hlog : Real.log (B:ℝ) ≤ 16 * k * sieveMass R := by
    unfold B
    rw [Nat.cast_pow, Real.log_pow]
    calc
      _ ≤ (2*(k:ℝ)) * (8*sieveMass R) :=
        mul_le_mul (by exact_mod_cast Nat.sub_le (2*k) 1) (log_sqrt_mass ht)
          (Real.log_nonneg (by exact_mod_cast ht)) (by positivity)
      _ = _ := by ring
  have hlog₀ : 0 ≤ Real.log (B:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ B from one_le_pow₀ ht))
  have hrate : 2*(1+2*Real.log B) ≤ (3+64*(k:ℝ))*sieveMass R := by
    linarith only [hlog, hM]
  change pvBudget C X B R ≤ (5+64*(k:ℝ)) * (X:ℝ) * sieveMass R
  calc
    _ = ((X:ℝ)+1)*sieveMass R +
        ((C:ℝ)*(R:ℝ)^4*B) * (2*(1+2*Real.log B)) := by unfold pvBudget pvRate; ring
    _ ≤ ((X:ℝ)+X)*sieveMass R + (X:ℝ)*((3+64*(k:ℝ))*sieveMass R) :=
      add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right hX _) hM₀)
        (mul_le_mul hprod' hrate (by positivity) (by positivity))
    _ = _ := by ring

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveSupplyV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic DiscreteZL.Lift

def cleanPool (β H : ℝ) (V : ℕ) : Finset ℕ :=
  (safe ((9239:ℕ):ZMod 18480) (β-1/2) H V).filter fun d => V^2 < d

lemma clean_spec {β H : ℝ} {V d : ℕ} (hd : d ∈ cleanPool β H V) :
    ∃ _ : Fact d.Prime, d ∈ classPool V ∧ V^2 < d ∧
      ∀ (q : ℕ) [NeZero q], q ∣ 18480 → ∀ s : ℂ, β ≤ s.re → |s.im| ≤ H →
        twistFree d q s := by
  classical
  obtain ⟨hs, hv⟩ := mem_filter.mp hd
  obtain ⟨hm, hbad⟩ := mem_sdiff.mp hs
  rw [correct_pool] at hm
  obtain ⟨_, ht, hp, hr⟩ := mem_pool_iff.mp hm
  let hf : Fact d.Prime := ⟨hp⟩
  refine ⟨hf, hm, hv, ?_⟩
  intro q _ hq s hz hH
  obtain ⟨h₈, hcop⟩ := residue_class hr
  apply Bagua.divisors_free (by omega) hcop hq
  intro ξ hz₀
  exact hbad (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hp.pos, ht⟩, hf, h₈, hcop, ξ, s, by linarith, hH, hz₀⟩)

theorem clean_supply {β : ℝ} (hb : 1/2 < β) (H : ℝ) :
    ∀ᶠ V : ℕ in atTop, 0 < (classPool V).card ∧
      (classPool V).card ≤ 4 * (cleanPool β H V).card := by
  have h : IsUnit ((9239:ℕ):ZMod 18480) := (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
  filter_upwards [reservoir h (sub_pos.mpr hb) H,
    ClassSupply.dominates h (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) ≤ 2 by norm_num)]
    with V hr hv
  rw [correct_pool] at hr hv
  have hsmall : 2 * (2 * V^2) < (classPool V).card := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
      show ((4:ℕ):ℝ) * (1 - 1/2) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hv
    exact_mod_cast hv
  let D := safe ((9239:ℕ):ZMod 18480) (β-1/2) H V
  have hsub : D \ Ioc 0 (V^2) ⊆ cleanPool β H V := by
    intro d hd
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hd
    have hpos : 0 < d := (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hm).1).1).1.bot_lt
    exact mem_filter.mpr ⟨hm, lt_of_not_ge fun hle => hn (mem_Ioc.mpr ⟨hpos, hle⟩)⟩
  have hc : D.card ≤ (cleanPool β H V).card + V^2 := by
    apply (card_le_card_sdiff_add_card (s := D) (t := Ioc 0 (V^2))).trans
    exact Nat.add_le_add (card_le_card hsub) (by simp)
  have hh : (classPool V).card < 2 * D.card := hr.2
  exact ⟨hr.1, by omega⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePacketV1 -/
section
open Finset Filter
open scoped Classical
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic DiscreteZL.Lift
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
variable {U B R X V k t K : ℕ} {P D : Finset ℕ} {ι : Type*}
    (I : Finset ι) (a : ι → ℕ → ℂ)

lemma interval_packets (hs : ∀ n ∈ P, 0 < n ∧ n ≤ U) : packetSupport P U := by
  intro n h
  obtain ⟨hn,hb⟩ := hs n h
  obtain ⟨_,_,h₁,h₂⟩ := core_spec hn
  have hc : coRoot n ≤ coRoot n ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  exact ⟨hn,h₁.trans hb,hc.trans (h₂.trans hb)⟩

lemma valid_image (hs : packetSupport P U) (hu : U ≤ B) : validLabels (labels P) B := by
  intro b hb
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
  obtain ⟨hp,hb,_⟩ := hs n hn
  obtain ⟨h₀,h₁,_⟩ := core_spec hp
  exact ⟨h₀,h₁,hb.trans hu⟩

lemma valid_card (hs : validLabels P B) : P.card ≤ B := by
  have h : P ⊆ Ioc 0 B := fun b hb => mem_Ioc.mpr ⟨(hs b hb).1.pos,(hs b hb).2.2⟩
  simpa using card_le_card h

lemma packet_rows (hs : packetSupport P U) {d : ℕ} [Fact d.Prime] (hd : d%8 = 7)
    (hu : U < d) : rows I P a d = jrows I (labels P) (packets P a) d := by
  rw [jrows_packets]
  refine sum_congr rfl fun i _ => ?_
  congr 2
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h₁,_,h₃⟩ := hs n hn
  have h₀ : ¬d ∣ coRoot n := fun hv =>
    (not_le.mpr (h₃.trans_lt hu)) (Nat.le_of_dvd (coRoot_pos h₁) hv)
  rw [core_split hd h₁,ite_eq_right h₀]

lemma pv_rows (hs : validLabels P B) (hb : 1 ≤ B) (R X : ℕ) :
    ∑ n ∈ range (X+1), (amp R n)^2 * jrows I P a n ≤
      pvBudget P.card X B R * trace I P a := by
  have h₀ : 0 ≤ (R:ℝ)^4 * pvRate B :=
    mul_nonneg (by positivity) (le_trans zero_le_one (jacobi_rate hb))
  unfold jrows trace
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sum]
  have H := column_complex h₀ (jacobi_gram hs R X) (a i)
  refine le_trans ?_ H
  refine le_of_eq (sum_congr rfl fun n _ => ?_)
  have he : ∑ p ∈ P, a i p * (jacobiColumn R p n : ℂ) =
      (amp R n:ℂ) * ∑ p ∈ P, a i p * (jcol p n:ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [jacobiColumn,Complex.ofReal_mul]
    ring
  rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem pv_select (hs : packetSupport P U) (hu : U ≤ B) (hb : 1 ≤ B)
    (hD : D ⊆ classPool V) (ht : ∀ d ∈ D, U < d) (hr : R ≤ V) :
    sieveMass R ^ 2 * ∑ d ∈ D, rows I P a d ≤
      pvBudget (labels P).card (V^4) B R * packetMass I P a := by
  refine le_trans ?_ (pv_rows I (packets P a) (valid_image hs hu) hb R (V^4))
  rw [mul_sum]
  calc
    _ = ∑ d ∈ D, (amp R d)^2 * jrows I (labels P) (packets P a) d := by
      refine sum_congr rfl fun d hm => ?_
      obtain ⟨hlt,_,hp,hr'⟩ := mem_pool_iff.mp (hD hm)
      let _ : Fact d.Prime := ⟨hp⟩
      rw [amp_prime hp (hr.trans_lt hlt),packet_rows I a hs (by omega : d%8 = 7) (ht d hm)]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact fun d hm => mem_range.mpr (Nat.lt_succ_of_le (mem_pool_iff.mp (hD hm)).2.1)
      · exact fun d _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem pv_mean (hs : packetSupport P U) (hu : U ≤ t^(2*k-1)) (hk : 1 ≤ k)
    (ht : 1 ≤ t) (hd : D ⊆ classPool (t^k)) (hU : ∀ d ∈ D, U < d) :
    sieveMass t.sqrt * ∑ d ∈ D, rows I P a d ≤
      (5+64*(k:ℝ)) * (((t^k)^4:ℕ):ℝ) * packetMass I P a := by
  have hr : 1 ≤ t.sqrt := Nat.le_sqrt'.mpr (by simpa using ht)
  have hr' : t.sqrt ≤ t^k :=
    (Nat.sqrt_le_self _).trans (Nat.le_self_pow (by omega : k ≠ 0) _)
  have hb : 1 ≤ t^(2*k-1) := Nat.one_le_pow _ _ ht
  have hm : 0 ≤ packetMass I P a := nonneg _ _ _
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one (mass_ge hr))
  rw [← mul_assoc,← sq]
  exact (pv_select I a hs hu hb hd hU hr').trans
    ((mul_le_mul_of_nonneg_right (cost_bound ht hk (valid_card (valid_image hs hu))) hm).trans_eq
      (by ring))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveScaleV1 -/
section
open Filter
namespace AegisOmega.KernelMean.Packet.Dyadic

theorem squeeze_window {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ T : ℕ, ∀ᶠ U : ℕ in atTop,
      ∃ t : ℕ, T ≤ t ∧ U ≤ t^(2*k-1) ∧ (((t^k)^4:ℕ):ℝ) ≤ (U:ℝ)^(2+ε) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((3+ε)/(2*ε))
  have hk' : 0 < k := by
    exact_mod_cast (lt_trans (by positivity) hk : 0 < (k : ℝ))
  let N := 2*k-1
  let M := 4*k
  have hn : N ≠ 0 := by unfold N; omega
  have hexp : ((M+1 : ℕ) : ℝ) ≤ (2+ε) * (N:ℝ) := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2*ε)).mp hk
    unfold M N
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k)]
    push_cast
    linarith
  refine ⟨k, hk', ?_⟩
  intro T
  filter_upwards [eventually_ge_atTop (T^N), eventually_ge_atTop 1,
    eventually_ge_atTop ((2^N)^M)] with U hT hU hC
  let s := Nat.nthRoot N U
  have hs : 1 ≤ s := (Nat.le_nthRoot_iff hn).mpr (by simpa using hU)
  have hTs : T ≤ s := (Nat.le_nthRoot_iff hn).mpr hT
  refine ⟨s+1, hTs.trans (Nat.le_succ s), (Nat.lt_pow_nthRoot_add_one hn U).le, ?_⟩
  have hround : (s+1)^N ≤ 2^N * U := by
    calc
      _ ≤ (2*s)^N := Nat.pow_le_pow_left (by omega) _
      _ = 2^N * s^N := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_nthRoot_le (.inl hn))
  have hpow : (((s+1)^k)^4)^N ≤ U^(M+1) := by
    rw [← pow_mul (s+1) k 4, Nat.mul_comm k 4]
    change ((s+1)^M)^N ≤ _
    rw [← pow_mul, Nat.mul_comm M N, pow_mul, pow_succ']
    calc
      _ ≤ (2^N * U)^M := Nat.pow_le_pow_left hround _
      _ = (2^N)^M * U^M := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ hC
  have hU' : (1:ℝ) ≤ U := by exact_mod_cast hU
  apply le_of_pow_le_pow_left₀ hn (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hU' hexp)
  rw [Real.rpow_natCast]
  exact_mod_cast hpow

end AegisOmega.KernelMean.Packet.Dyadic
end

/- AegisSieveFullV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
variable {U k t V K d : ℕ} {P D : Finset ℕ} {X C ε : ℝ}

lemma mem_primesTo (hx : 0 ≤ X) :
    d ∈ primesTo U X ↔ U < d ∧ (d:ℝ) ≤ X ∧ d.Prime ∧ d % 18480 = 9239 := by
  simp only [primesTo,mem_filter,mem_Ioc,Nat.le_floor_iff hx,and_assoc]

theorem RowMean.many (h : RowMean U D C) {ι : Type*} (I : Finset ι)
    (a : ι → ℕ → ℂ) (hp : packetSupport P U) :
    ∑ d ∈ D, rows I P a d ≤ D.card * (C * packetMass I P a) := by
  unfold rows packetMass trace
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa only [rows,packetMass,trace,sum_singleton,packets] using
    h {()} P (fun _ => a i) hp

theorem last_scale (hk : 1 ≤ k) (hx : 0 ≤ X)
    (ht : (((t^k)^4:ℕ):ℝ) ≤ X) :
    ∃ v : ℕ, t ≤ v ∧ (((v^k)^4:ℕ):ℝ) ≤ X ∧ X < ((((v+1)^k)^4:ℕ):ℝ) := by
  have hn : k*4 ≠ 0 := by omega
  let v := Nat.nthRoot (k*4) ⌊X⌋₊
  simp only [← pow_mul] at ht ⊢
  exact ⟨v,(Nat.le_nthRoot_iff hn).mpr (Nat.le_floor ht),
    (Nat.le_floor_iff hx).mp (Nat.pow_nthRoot_le (.inl hn)),
    (Nat.floor_lt hx).mp (Nat.lt_pow_nthRoot_add_one hn _)⟩

lemma small_row {ι : Type*} (I : Finset ι) (a : ι → ℕ → ℂ)
    (hp : packetSupport P U) (hx : 0 ≤ X) (hd : d ∈ primesTo U X) :
    rows I P a d ≤ U * packetMass I P a := by
  obtain ⟨hu,_,hpr,hc⟩ := (mem_primesTo hx).mp hd
  let _ : Fact d.Prime := ⟨hpr⟩
  rw [packet_rows I a hp (by omega : d % 8 = 7) hu, jrows, packetMass, trace, mul_sum]
  refine sum_le_sum fun i _ => ?_
  let f (b : ℕ) := ‖packets P a i b‖
  have hb : (↑(labels P).card : ℝ) ≤ U :=
    Nat.cast_le.mpr (valid_card (valid_image hp le_rfl))
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  calc
    _ ≤ (∑ b ∈ labels P, 1 * f b)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      refine sum_le_sum fun b _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (jacobi_small _ _)
    _ ≤ _ := by
      apply (sum_mul_sq_le_sq_mul_sq (labels P) (fun _ => (1:ℝ)) f).trans
      simp only [one_pow,sum_const,nsmul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _)

lemma small_cost {V' : ℕ} (hV : 1 ≤ V) (hu : U ≤ V^2)
    (hb : V' ≤ 2^k * V)
    (hl : ((V^4:ℕ):ℝ) ≤ 4 * D.card * (K * Real.log (V^4:ℕ))) :
    (V':ℝ) * U ≤ D.card * (16 * (2:ℝ)^k * K) := by
  have h : (0:ℝ) < V := by exact_mod_cast hV
  have hl' : (V:ℝ)^4 ≤ 4 * D.card * (K * (4 * (V:ℝ))) := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl
    apply hl.trans
    gcongr
    exact Real.log_le_self (by positivity)
  apply le_of_mul_le_mul_right _ h
  calc
    _ ≤ ((2:ℝ)^k * V) * (V:ℝ)^2 * V := by
      have h' : (V':ℝ) ≤ (2:ℝ)^k * V := by exact_mod_cast hb
      have h'' : (U:ℝ) ≤ (V:ℝ)^2 := by exact_mod_cast hu
      gcongr
    _ = (2:ℝ)^k * V^4 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl' (by positivity : (0:ℝ) ≤ 2^k)).trans_eq (by ring)

lemma upper_cost (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hl : (((t^k)^4:ℕ):ℝ) ≤ 4 * D.card * (K * Real.log ((t^k)^4:ℕ))) :
    (((((t+1)^k)^4):ℕ):ℝ) ≤ D.card * (4 * ((2:ℝ)^k)^4 * K * (32*k)) *
      sieveMass (t+1).sqrt := by
  have hb : (t+1)^k ≤ 2^k * t^k := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have hb' : ((((t+1)^k)^4:ℕ):ℝ) ≤ ((2:ℝ)^k)^4 * (((t^k)^4:ℕ):ℝ) := by
    exact_mod_cast ((Nat.pow_le_pow_left hb 4).trans_eq (mul_pow _ _ _))
  have hh := (Nat.pow_le_pow_left (Nat.le_succ t) k)
  have hlog : Real.log ((t^k)^4:ℕ) ≤ 32*(k:ℝ) * sieveMass (t+1).sqrt := by
    apply le_trans _ (scale_log (Nat.succ_pos t) hk)
    apply Real.log_le_log
    · exact_mod_cast (show 0 < (t^k)^4 by have : 0 < t := ht; positivity)
    exact Nat.cast_le.mpr (Nat.pow_le_pow_left hh 4)
  apply hb'.trans
  apply (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ (2^k)^4)).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg K))
      (by positivity : (0:ℝ) ≤ 4 * D.card)) (by positivity : (0:ℝ) ≤ (2^k)^4)).trans_eq (by ring)

def fullConstant (k K : ℕ) : ℝ :=
  16 * (2:ℝ)^k * K + (5+64*(k:ℝ)) * (4 * ((2:ℝ)^k)^4 * K * (32*k))

lemma complete_mean (hk : 1 ≤ k) (ht : 1 ≤ t) (hu : U ≤ t^(2*k-1))
    (hx : 0 ≤ X) (htx : X < ((((t+1)^k)^4:ℕ):ℝ))
    (hl : (((t^k)^4:ℕ):ℝ) ≤ 4 * (primesTo U X).card * (K * Real.log ((t^k)^4:ℕ))) :
    RowMean U (primesTo U X) (fullConstant k K) := by
  let D := primesTo U X
  let V := (t+1)^k
  let G := D.filter fun d => V < d
  have hg : G ⊆ classPool V := by
    intro d hd
    obtain ⟨hdD,hvd⟩ := mem_filter.mp hd
    obtain ⟨_,hup,hp,hc⟩ := (mem_primesTo hx).mp hdD
    exact mem_pool_iff.mpr ⟨hvd,Nat.cast_le.mp (hup.trans htx.le),hp,hc⟩
  have hsmall : D \ G ⊆ Ioc 0 V := by
    intro d hd
    obtain ⟨hdD,hdG⟩ := mem_sdiff.mp hd
    exact mem_Ioc.mpr ⟨((mem_primesTo hx).mp hdD).2.2.1.pos,
      le_of_not_gt fun h => hdG (mem_filter.mpr ⟨hdD,h⟩)⟩
  have hcard : (↑(D \ G).card:ℝ) ≤ V := Nat.cast_le.mpr (by simpa using card_le_card hsmall)
  have hv : U ≤ (t^k)^2 := by
    rw [← pow_mul, Nat.mul_comm k]
    exact hu.trans (Nat.pow_le_pow_right ht (by omega))
  have hV : V ≤ 2^k * t^k := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have hb := small_cost (Nat.one_le_pow k t ht) hv hV hl
  have hu' := hu.trans (Nat.pow_le_pow_left (Nat.le_succ t) (2*k-1))
  have hc := upper_cost hk ht hl
  have hr : 1 ≤ (t+1).sqrt := Nat.le_sqrt'.mpr (by simp)
  intro I P a hs
  have hm : 0 ≤ packetMass I P a := nonneg _ _ _
  have he : ∑ d ∈ D \ G, rows I P a d ≤
      D.card * (16 * (2:ℝ)^k * K) * packetMass I P a := by
    apply (sum_le_sum (s := D \ G) (fun d hd =>
      small_row I a hs hx (mem_sdiff.mp hd).1)).trans
    rw [sum_const,nsmul_eq_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg U)).trans hb) hm
  rw [← sum_sdiff (show G ⊆ primesTo U X from filter_subset _ _)]
  let A : ℝ := (5+64*(k:ℝ)) * (4 * ((2:ℝ)^k)^4 * K * (32*k))
  have hb' : ∑ d ∈ G, rows I P a d ≤ D.card * A * packetMass I P a := by
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one (mass_ge hr))
    apply (pv_mean I a hs hu' hk (Nat.succ_pos t) hg
      (fun d hd => ((mem_primesTo hx).mp (mem_filter.mp hd).1).1)).trans
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by positivity : (0:ℝ) ≤ 5+64*(k:ℝ))) hm).trans_eq (by unfold A D;ring)
  exact (add_le_add he hb').trans_eq (by unfold A D fullConstant; ring)

lemma in_full {d : ℕ} : d ∈ fullWindow ε U ↔
    U < d ∧ (d:ℝ) ≤ (U:ℝ)^(2+ε) ∧ d.Prime ∧ d % 18480 = 9239 :=
  mem_primesTo (by positivity)

private lemma sample_lower (hu : U ≤ V^2)
    (hm : ((V^4:ℕ):ℝ) ≤ X)
    (hc : (classPool V).card ≤ 4 * (cleanPool 1 0 V).card)
    (hl : ((V^4:ℕ):ℝ) ≤ (classPool V).card * (K * Real.log (V^4:ℕ)))
    (hv : 1 ≤ V) :
    ((V^4:ℕ):ℝ) ≤ 4 * (primesTo U X).card * (K * Real.log (V^4:ℕ)) := by
  have hsub : cleanPool 1 0 V ⊆ primesTo U X := by
    intro d hd
    obtain ⟨_,hv',hvd,_⟩ := clean_spec hd
    obtain ⟨_,hh,hp,he⟩ := mem_pool_iff.mp hv'
    exact (mem_primesTo ((Nat.cast_nonneg _).trans hm)).mpr
      ⟨hu.trans_lt hvd,(Nat.cast_le.mpr hh).trans hm,hp,he⟩
  have h : ((classPool V).card:ℝ) ≤ 4 * (primesTo U X).card := by
    exact_mod_cast hc.trans (Nat.mul_le_mul_left 4 (card_le_card hsub))
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ (↑(V^4:ℕ):ℝ) by
    exact_mod_cast Nat.one_le_pow 4 V hv)
  exact hl.trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem full_mean (he : 0 < ε) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ᶠ U : ℕ in atTop,
      (fullWindow ε U).Nonempty ∧
      (U:ℝ)^(2+ε) ≤ (fullWindow ε U).card * (L * Real.log U) ∧
      RowMean U (fullWindow ε U) C := by
  obtain ⟨k,hk,hw⟩ := squeeze_window he
  obtain ⟨K,hK,hL⟩ := lower
  obtain ⟨T,hT⟩ := eventually_atTop.1 (clean_supply (by norm_num : (1:ℝ)/2 < 1) 0)
  let L := ((2:ℝ)^k)^4 * 4 * K * (2+ε)
  refine ⟨fullConstant k K,L,by unfold fullConstant; positivity,by unfold L; positivity,?_⟩
  filter_upwards [hw (T+18480+K),eventually_ge_atTop 1] with U hU h1
  obtain ⟨t,ht,hu,htx⟩ := hU
  obtain ⟨v,hv,hlo,hup⟩ := last_scale hk (by positivity) htx
  have hv' : 1 ≤ v := by omega
  have hvol : U ≤ v^(2*k-1) := hu.trans (Nat.pow_le_pow_left hv _)
  have hsq : U ≤ (v^k)^2 := by
    rw [← pow_mul,Nat.mul_comm k]; exact hvol.trans (Nat.pow_le_pow_right hv' (by omega))
  have hp : v ≤ v^k := Nat.le_self_pow (by omega) v
  have hsub := hT (v^k) (by omega)
  have hl := sample_lower hsq hlo hsub.2 (hL _ (by omega) (by omega)) (by omega)
  have hpos : (0:ℝ) < (((v^k)^4:ℕ):ℝ) := by positivity
  have hn : (fullWindow ε U).Nonempty := by
    by_contra! h
    change primesTo U ((U:ℝ)^(2+ε)) = ∅ at h
    simp only [h,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hl
    exact (not_lt_of_ge hl) hpos
  refine ⟨hn,?_,complete_mean hk hv' hvol (by positivity) hup hl⟩
  have hh := Real.log_le_log hpos hlo
  rw [Real.log_rpow (by positivity : (0:ℝ) < U)] at hh
  have hround : (v+1)^k ≤ 2^k * v^k := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have hround' : ((((v+1)^k)^4:ℕ):ℝ) ≤ ((2:ℝ)^k)^4 * (((v^k)^4:ℕ):ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left hround 4).trans_eq (mul_pow _ _ _)
  have hl' := hl.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg K)) (by positivity))
  exact (hup.le.trans hround').trans
    ((mul_le_mul_of_nonneg_left hl' (by positivity : (0:ℝ) ≤ (2^k)^4)).trans_eq
      (by unfold fullWindow L; ring))

end AegisOmega.KernelMean.Packet.Dyadic
end
end
