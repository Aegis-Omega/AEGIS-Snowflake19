/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Tracks

/-! Endpoint and maximal inequalities on one pool. -/

@[expose] public section

/- AegisSieveJointV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open DiscreteZL DiscreteZL.Lift

def Together (Q : ℕ) (K : Set ℂ) (β α γ : ℝ) (U d : ℕ) (b : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ χ : DirichletCharacter ℂ q,
    Within χ γ K U d b ∧ Within χ α {1} U d b ∧ tailCost χ β α U d ≤ b

theorem all_controls (Q : ℕ) (he : 0 < ε) (hα : 0 < α) (ha : α < 1/2)
    (hb : 1 < β + α) (hg : 0 < γ) (hK : IsCompact K)
    (hs : ∀ s ∈ K, γ < s.re - 1/2) : MeanControl ε (Together Q K β α γ) := by
  let P := fun (i : Fin Q) (U d : ℕ) (b : ℝ) =>
    ∀ χ : DirichletCharacter ℂ (i.val+1), Within χ γ K U d b ∧
      Within χ α {1} U d b ∧ tailCost χ β α U d ≤ b
  have h : ∀ i, MeanControl ε (P i) := by
    intro i
    refine MeanControl.finite (P:=fun (χ : DirichletCharacter ℂ (i.val+1)) U d b =>
      Within χ γ K U d b ∧ Within χ α {1} U d b ∧ tailCost χ β α U d ≤ b) ?_
    intro χ
    have h1 := within_mean χ he hα (isCompact_singleton (x:=(1:ℂ)))
      (by intro s h;simp only [Set.mem_singleton_iff] at h;rw [h,Complex.one_re]; linarith)
    exact (within_mean χ he hg hK hs).pair (h1.pair (tail_control χ he hα ha hb))
  apply (MeanControl.finite h).mono
  apply Eventually.of_forall
  intro U d _ b _ ht q hq hq'
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ i => exact ht ⟨i,by omega⟩

theorem at_level [NeZero q] [Fact d.Prime] (hq : q ≤ Q) (hu : Q ≤ U)
    (hd : d ∈ fullWindow ε U) (hb : 0 ≤ b)
    (hα : 0 < α) (hβ : 0 ≤ β) (hβα : 1 < β+α)
    (h1 : 2*b ≤ (U:ℝ)^α) (hg : 2*b ≤ (U:ℝ)^γ) (h : Together Q K β α γ U d b) :
    AtLevel q K β γ U d (charge b) (weightSum β α * (charge b+1)+b) := by
  have hqu := hq.trans hu
  have hk (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : s ∈ K) :=
    within_tracks χ hqu hd hb hg (h q hq χ).1 hs
  have h0 (χ : DirichletCharacter ℂ q) :=
    within_tracks χ hqu hd hb h1 (h q hq χ).2.1 (Set.mem_singleton (1:ℂ))
  have hc := centre_bound hqu hd hα h0
  have hv := aggregate_variation hqu hd hα hβα (fun χ => ⟨h0 χ,(h q hq χ).2.2⟩)
  exact ⟨hk,fun s hs χ => (hk χ s hs).ent hqu hd,
    fun s hs => residual_scaled hqu hd (fun χ => hk χ s hs),hc,hv,
    fun _ hn => volume_bound hβ hn hv,fun _ hx hy => real_bound hβ
      ((NeZero.one_le (n:=q)).trans hqu) hv hc hx hy⟩

lemma late_power (ha : 0 < α) (b : ℝ) :
    ∀ᶠ U : ℕ in atTop, 2*b ≤ (U:ℝ)^α :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2*b))

theorem quadratic_compact (he : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
    ∀ (Q : ℕ) (K : Set ℂ) (β γ : ℝ), 1/2 < β → 0 < γ → IsCompact K →
      (∀ s ∈ K, γ < s.re - 1/2) →
      ∃ B V : ℝ, 0 < B ∧ 0 ≤ V ∧ ∀ᶠ U : ℕ in atTop, ∀ (ι : Type*) (I : Finset ι)
        (T : Finset ℕ) (a : ι → ℕ → ℂ), packetSupport T U →
        ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ fullWindow ε U ∧
          (1-δ) * (fullWindow ε U).card ≤ (S.card:ℝ) ∧
          (U:ℝ)^(2+ε) ≤ S.card * (L * Real.log U) ∧
          ∀ d ∈ S, rows I T a d ≤ C * packetMass I T a ∧
            ∃ _ : Fact d.Prime, ∀ (q : ℕ) [NeZero q], q ≤ Q → AtLevel q K β γ U d B V := by
  obtain ⟨C,L,hC,hL,h⟩ := retain he hδ hδ'
  refine ⟨C,L,hC,hL,?_⟩
  intro Q K β γ hβ hg hK hs
  obtain ⟨α,hlo,ha⟩ := exists_between (show max 0 (1-β) < 1/2 by
    rw [max_lt_iff];constructor <;> linarith)
  obtain ⟨hα,hh⟩ := max_lt_iff.mp hlo
  have hb : 1 < β+α := by linarith
  obtain ⟨b,hb0,hb'⟩ := h _ (all_controls Q he hα ha hb hg hK hs)
  have hx : 0 < charge b := lt_of_lt_of_le (by positivity) (charge_bounds hb0).1
  have := weightSum_nonneg β α
  refine ⟨charge b,weightSum β α * (charge b+1)+b,hx,by positivity,?_⟩
  filter_upwards [hb',late_power hα b,late_power hg b,eventually_ge_atTop Q]
    with U hU h1 h2 hu
  intro ι I T a hp
  obtain ⟨S,hS,hsub,hcard,hlow,hw⟩ := hU ι I T a hp
  refine ⟨S,hS,hsub,hcard,hlow,?_⟩
  intro d hd
  obtain ⟨ht,hr⟩ := hw d hd
  have hd' := hsub hd
  let _ : Fact d.Prime := ⟨(in_full.mp hd').2.2.1⟩
  exact ⟨hr,inferInstance,fun q _ hq => at_level hq hu hd' hb0 hα (by linarith) hb h1 h2 ht⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLambdaPairsV1 -/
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
variable {m n : ℕ}

lemma core_dvd (n : ℕ) : oddCore n ∣ n := by
  have ht := Nat.ordCompl_dvd n 2
  rw [core_eq] at ht
  exact dvd_of_mul_left_dvd ht

lemma ordered_mangoldt (hm : Λ m ≠ 0) (hn : Λ n ≠ 0) (h : m ≤ n)
    {b : ℕ} (hb : b ≠ 1) (hbm : b ∣ m) (hbn : b ∣ n) : m ∣ n := by
  obtain ⟨p,i,hp,_,rfl⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp hm)
  obtain ⟨r,j,hr,_,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hn)
  by_cases hpr : p = r
  · subst r
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp h)
  · have hc := ((Nat.coprime_primes hp hr).mpr hpr).pow i j
    exact (hb ((hc.of_dvd_left hbm).eq_one_of_dvd hbn)).elim

lemma core_order (hm : Λ m ≠ 0) (hn : Λ n ≠ 0) (hc : oddCore m = oddCore n)
    (h : m ≤ n) (hb : oddCore m ≠ 1) : m ∣ n :=
  ordered_mangoldt hm hn h hb (core_dvd m) (hc ▸ core_dvd n)

def rootWeight (n : ℕ) : ℝ := Λ n / Real.sqrt (n:ℝ)

lemma rootWeight_nonneg (n : ℕ) : 0 ≤ rootWeight n :=
  div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)

def sameSquare (n : ℕ) : ℝ := if oddCore n = 1 then rootWeight n else 0

lemma sameSquare_nonneg (n : ℕ) : 0 ≤ sameSquare n := by
  unfold sameSquare;split <;> [exact rootWeight_nonneg _;exact le_rfl]

lemma even_mass {P : Finset ℕ} (hp : P ⊆ Ioc 0 U) (he : ∀ n ∈ P, 2 ∣ n) :
    ∑ n ∈ P, rootWeight n ≤ Real.log U := by
  let T := P.filter fun n => Λ n ≠ 0
  have heq : ∑ n ∈ T, rootWeight n = ∑ n ∈ P, rootWeight n := by
    refine sum_subset (filter_subset _ _) fun n hn hat => ?_
    have hz : Λ n = 0 := by
      by_contra hn'
      exact hat (mem_filter.mpr ⟨hn,hn'⟩)
    rw [rootWeight,hz,zero_div]
  rw [←heq]
  rcases T.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]
    rcases Nat.eq_zero_or_pos U with rfl|hu
    · simp
    exact Real.log_nonneg (by exact_mod_cast hu)
  let n := T.max' h
  have hn := mem_filter.mp (T.max'_mem h)
  obtain ⟨h0,hh⟩ := mem_Ioc.mp (hp hn.1)
  have hd : T ⊆ n.divisors := by
    intro m hm
    have hy := mem_filter.mp hm
    exact Nat.mem_divisors.mpr ⟨ordered_mangoldt hy.2 hn.2 (T.le_max' m hm) (by decide : 2 ≠ 1)
      (he _ hy.1) (he _ hn.1),h0.ne'⟩
  calc
    _ ≤ ∑ m ∈ T, Λ m := by
      refine sum_le_sum fun m hm => ?_
      have hm' := (mem_Ioc.mp (hp (mem_filter.mp hm).1)).1
      have ht : 1 ≤ Real.sqrt (m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm')
      exact div_le_self vonMangoldt_nonneg ht
    _ ≤ ∑ m ∈ n.divisors, Λ m := sum_le_sum_of_subset_of_nonneg hd
      (fun _ _ _ => vonMangoldt_nonneg)
    _ = Real.log n := vonMangoldt_sum
    _ ≤ Real.log U := Real.log_le_log (by positivity) (Nat.cast_le.mpr hh)

lemma square_mass {P : Finset ℕ} (hp : P ⊆ Ioc 0 U)
    (ho : ∀ n ∈ P, ¬ 2 ∣ n) (hc : ∀ n ∈ P, oddCore n = 1) :
    ∑ n ∈ P, rootWeight n ≤ 2 * Real.log U := by
  have sub : P ⊆ (Ioc 0 U).image fun m : ℕ => m^2 := by
    intro n hn
    obtain ⟨h0,h1⟩ := mem_Ioc.mp (hp hn)
    have hm := coRoot_pos h0
    have hx := core_eq n
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr (.inr (ho n hn)),
      hc n hn,mul_one] at hx
    have hr : coRoot n ≤ n := by
      calc
        _ ≤ coRoot n ^ 2 := Nat.le_self_pow (by decide) _
        _ = _ := hx.symm
    exact mem_image.mpr ⟨coRoot n,mem_Ioc.mpr ⟨hm,hr.trans h1⟩,hx.symm⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => rootWeight_nonneg i)).trans
  apply (sum_image_le_of_nonneg (fun i _ => rootWeight_nonneg i)).trans
  simpa only [rootWeight,vonMangoldt_apply_pow (by decide : (2:ℕ) ≠ 0),Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg _)] using ZLShim.sum_vonMangoldt_div_le U

theorem square_packet_mass (U : ℕ) :
    ∑ n ∈ Ioc 0 U, sameSquare n ≤ 3 * Real.log U := by
  let S := (Ioc 0 U).filter (fun n => oddCore n = 1)
  have hs : S ⊆ Ioc 0 U := filter_subset _ _
  unfold sameSquare
  rw [← sum_filter]
  change ∑ n ∈ S, rootWeight n ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun n => 2 ∣ n)]
  have he := even_mass (P:=S.filter fun n => 2 ∣ n) (Subset.trans (filter_subset _ _) hs)
    (fun _ hn => (mem_filter.mp hn).2)
  have ho := square_mass (P:=S.filter fun n => ¬2 ∣ n) (Subset.trans (filter_subset _ _) hs)
    (fun _ hn => (mem_filter.mp hn).2) (fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).2)
  linarith only [he,ho]

def harmΛ (n : ℕ) := Λ n / (n:ℝ)

lemma harmΛ_nonneg (n : ℕ) : 0 ≤ harmΛ n := div_nonneg vonMangoldt_nonneg (by positivity)

def divPrice (m n : ℕ) := if m ∣ n then Λ m * harmΛ n else 0

lemma divPrice_nonneg (m n : ℕ) : 0 ≤ divPrice m n := by
  unfold divPrice
  split
  · exact mul_nonneg vonMangoldt_nonneg (harmΛ_nonneg _)
  · exact le_rfl

lemma div_price_sum (U : ℕ) :
    ∑ m ∈ Ioc 0 U, ∑ n ∈ Ioc 0 U, divPrice m n ≤ 2*(Real.log U)^2 := by
  rcases Nat.eq_zero_or_pos U with rfl|hu
  · simp
  have hu' : (1:ℝ) ≤ U := by exact_mod_cast hu
  rw [sum_comm]
  calc
    _ ≤ ∑ n ∈ Ioc 0 U, Real.log U * harmΛ n := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h0,h1⟩ := mem_Ioc.mp hn
      unfold divPrice
      rw [←sum_filter,←sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (harmΛ_nonneg _)
      have hs : (Ioc 0 U).filter (fun m => m ∣ n) ⊆ n.divisors :=
        fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,h0.ne'⟩
      apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)).trans
      rw [vonMangoldt_sum]
      exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h1)
    _ ≤ _ := by
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (ZLShim.sum_vonMangoldt_div_le U)
        (Real.log_nonneg hu')).trans_eq (by ring)

def pricePair (m n : ℕ) :=
  divPrice m n + divPrice n m + sameSquare m * sameSquare n

lemma pricePair_nonneg (m n : ℕ) : 0 ≤ pricePair m n :=
  add_nonneg (add_nonneg (divPrice_nonneg _ _) (divPrice_nonneg _ _))
    (mul_nonneg (sameSquare_nonneg _) (sameSquare_nonneg _))

lemma square_order {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    Λ m * harmΛ n ≤ rootWeight m * rootWeight n := by
  have hn := hm.trans_le h
  have hsq : Real.sqrt (m:ℝ) * Real.sqrt (n:ℝ) ≤ (n:ℝ) :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr h))
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _))
  unfold rootWeight harmΛ
  rw [div_mul_div_comm,←mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
    (by positivity) hsq

lemma ordered_price (hm : 0 < m) (h : m ≤ n) (hc : oddCore m = oddCore n) :
    (m:ℝ) * (harmΛ m * harmΛ n) ≤ pricePair m n := by
  rw [← mul_assoc,show (m:ℝ)*harmΛ m = Λ m from mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  by_cases hb : oddCore m = 1
  · have he := square_order hm h
    have hs : Λ m * harmΛ n ≤ sameSquare m * sameSquare n := by
      rwa [sameSquare,sameSquare,ite_eq_left hb,ite_eq_left (hc.symm.trans hb)]
    exact hs.trans (le_add_of_nonneg_left (add_nonneg (divPrice_nonneg _ _) (divPrice_nonneg _ _)))
  by_cases h₁ : Λ m = 0
  · rw [h₁,zero_mul]
    exact pricePair_nonneg _ _
  by_cases h₂ : Λ n = 0
  · rw [harmΛ,h₂,zero_div,mul_zero]
    exact pricePair_nonneg _ _
  have hd := core_order h₁ h₂ hc h hb
  have he : Λ m * harmΛ n = divPrice m n := (ite_eq_left hd).symm
  rw [he,pricePair]
  exact (le_add_of_nonneg_right (divPrice_nonneg n m)).trans
    (le_add_of_nonneg_right (mul_nonneg (sameSquare_nonneg _) (sameSquare_nonneg _)))

lemma min_price (hm : 0 < m) (hn : 0 < n) (hc : oddCore m = oddCore n) :
    ((min m n:ℕ):ℝ) * (harmΛ m * harmΛ n) ≤ pricePair m n := by
  rcases le_total m n with h|h
  · rw [min_eq_left h];exact ordered_price hm h hc
  rw [min_eq_right h,mul_comm (harmΛ m),show pricePair m n = pricePair n m by unfold pricePair;ring]
  exact ordered_price hn h hc.symm

theorem pairs_total (U : ℕ) :
    ∑ m ∈ Ioc 0 U, ∑ n ∈ Ioc 0 U, pricePair m n ≤ 13*(Real.log U)^2 := by
  have hx := div_price_sum U
  have hy : ∑ m ∈ Ioc 0 U, ∑ n ∈ Ioc 0 U, divPrice n m ≤ 2*(Real.log U)^2 := by
    rw [sum_comm]; exact hx
  have hs := pow_le_pow_left₀ (sum_nonneg (s:=Ioc 0 U) fun n _ => sameSquare_nonneg n)
    (square_packet_mass U) 2
  rw [sq,sum_mul_sum] at hs
  simp only [pricePair,sum_add_distrib]
  linarith only [hx,hy,hs]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLambdaEnergyV1 -/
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
variable {m n : ℕ} {C : ℝ}

def tailSquares (χ : DirichletCharacter ℂ q) (U d : ℕ) :=
  ∑ k ∈ range (U+1), ‖primePoly χ U d 1 - primePoly χ k d 1‖^2

omit [NeZero q] in
lemma tailSquares_eq (χ : DirichletCharacter ℂ q) (U d : ℕ) :
    tailSquares χ U d = rows (range (U+1)) (Ioc 0 U) (tailRow χ 0) d := by
  refine sum_congr rfl fun k hk => ?_
  rw [tail_row_eq χ 0 (Nat.le_of_lt_succ (mem_range.mp hk)),Real.rpow_zero,
    Complex.ofReal_one,one_mul]

omit [NeZero q] in
lemma lambda_row_norm (χ : DirichletCharacter ℂ q) (k n : ℕ) :
    ‖tailRow χ 0 k n‖ ≤ harmΛ n := by
  rw [tailRow]
  split
  · simp only [Real.rpow_zero,Complex.ofReal_one,one_mul,seriesTerm,Complex.cpow_one,
      norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)) (by positivity)
  · rw [norm_zero];exact harmΛ_nonneg n

omit [NeZero q] in
lemma simultaneous_cost (χ : DirichletCharacter ℂ q) (hm : m ∈ Ioc 0 U) (hn : n ∈ Ioc 0 U)
    (hc : oddCore m = oddCore n) :
    ∑ k ∈ range (U+1), ‖tailRow χ 0 k m‖*‖tailRow χ 0 k n‖ ≤ pricePair m n := by
  apply le_trans _ (min_price (mem_Ioc.mp hm).1 (mem_Ioc.mp hn).1 hc)
  have hI : (range (U+1)).filter (fun k => k < min m n) = range (min m n) := by
    ext k
    have hh := (mem_Ioc.mp hm).2
    simp only [mem_filter,mem_range,lt_min_iff]
    omega
  calc
    _ ≤ ∑ k ∈ range (U+1), if k < min m n then harmΛ m * harmΛ n else 0 := by
      refine sum_le_sum fun k _ => ?_
      split_ifs with h
      · exact mul_le_mul (lambda_row_norm χ k m) (lambda_row_norm χ k n)
          (norm_nonneg _) (harmΛ_nonneg _)
      · by_cases hkm : k < m
        · have hkn : ¬ k < n := fun hkn => h (lt_min hkm hkn)
          simp only [tailRow,ite_eq_right hkn,norm_zero,mul_zero,le_refl]
        · simp only [tailRow,ite_eq_right hkm,norm_zero,zero_mul,le_refl]
    _ = _ := by rw [← sum_filter,hI,sum_const,card_range,nsmul_eq_mul]

lemma packet_accumulated {ι : Type*} (I : Finset ι) (a : ι → ℕ → ℂ) (U b : ℕ)
    (hp : ∀ m ∈ Ioc 0 U, ∀ n ∈ Ioc 0 U, oddCore m = oddCore n →
      ∑ i ∈ I, ‖a i m‖ * ‖a i n‖ ≤ pricePair m n) :
    ∑ k ∈ I, ‖packets (Ioc 0 U) a k b‖^2 ≤
      ∑ m ∈ (Ioc 0 U).filter (fun i => oddCore i = b),
        ∑ n ∈ Ioc 0 U, pricePair m n := by
  let S := (Ioc 0 U).filter (fun i => oddCore i = b)
  let f := fun k n => ‖a k n‖
  calc
    _ ≤ ∑ k ∈ I, (∑ m ∈ S, f k m)^2 := by
      refine sum_le_sum fun k _ => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = ∑ m ∈ S, ∑ n ∈ S, ∑ k ∈ I, f k m * f k n := by
      simp only [sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun m hm => ?_
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show S ⊆ Ioc 0 U from filter_subset _ _)
        (fun n _ _ => pricePair_nonneg m n))
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hm',hb⟩ := mem_filter.mp hm
      obtain ⟨hn',hb'⟩ := mem_filter.mp hn
      exact hp m hm' n hn' (hb.trans hb'.symm)

theorem integrated_packet {ι : Type*} (I : Finset ι) (a : ι → ℕ → ℂ) (U : ℕ)
    (hp : ∀ m ∈ Ioc 0 U, ∀ n ∈ Ioc 0 U, oddCore m = oddCore n →
      ∑ i ∈ I, ‖a i m‖ * ‖a i n‖ ≤ pricePair m n) :
    packetMass I (Ioc 0 U) a ≤ 13*(Real.log U)^2 := by
  unfold packetMass trace
  rw [sum_comm]
  have hm : ∀ n ∈ Ioc 0 U, oddCore n ∈ labels (Ioc 0 U) :=
    fun _ hn => mem_image_of_mem _ hn
  apply le_trans _ (pairs_total U)
  rw [← sum_fiberwise_of_maps_to hm (fun m => ∑ n ∈ Ioc 0 U, pricePair m n)]
  exact sum_le_sum fun b _ => packet_accumulated I a U b hp

omit [NeZero q] in
theorem lambda_packet_mass (χ : DirichletCharacter ℂ q) (U : ℕ) :
    packetMass (range (U+1)) (Ioc 0 U) (tailRow χ 0) ≤ 13*(Real.log U)^2 :=
  integrated_packet _ _ _ (fun _ hm _ hn => simultaneous_cost χ hm hn)

omit [NeZero q] in
theorem square_mean_log (χ : DirichletCharacter ℂ q) {D : Finset ℕ}
    (hC : 0 ≤ C) (h : RowMean U D C) :
    ∑ d ∈ D, tailSquares χ U d ≤ D.card * (C * (13 * (Real.log U)^2)) := by
  simp only [tailSquares_eq]
  exact (h.many (range (U+1)) (tailRow χ 0)
    (interval_packets fun _ hn => mem_Ioc.mp hn)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (lambda_packet_mass χ U) hC) (Nat.cast_nonneg _))

omit [NeZero q] in
theorem square_control (χ : DirichletCharacter ℂ q) (he : 0 < ε) :
    MeanControl ε (fun U d b => tailSquares χ U d ≤ b * (Real.log U)^2) := by
  obtain ⟨C,_,hC,_,hD⟩ := full_mean he
  refine ⟨C*13,by positivity,?_⟩
  filter_upwards [hD,eventually_gt_atTop 1] with U hU hu
  have hl := Real.log_pos (show (1:ℝ) < U by exact_mod_cast hu)
  have hl' : 0 < (Real.log U)^2 := by positivity
  have hp (d : ℕ) : 0 ≤ tailSquares χ U d := sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨fun d => tailSquares χ U d / (Real.log U)^2,?_,?_⟩
  · rw [←sum_div,div_le_iff₀ hl']
    exact (square_mean_log χ hC.le hU.2.2).trans_eq (by ring)
  · exact fun d _ => ⟨div_nonneg (hp d) hl'.le,fun _ hb => (div_le_iff₀ hl').mp hb⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveEndpointV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open DiscreteZL DiscreteZL.Lift

def rootCost (U : ℕ) (α B b x : ℝ) :=
  x * (B / (U:ℝ)^α) + Real.sqrt x * Real.sqrt b * Real.log U

variable {w : ℕ → ℝ} {x : ℝ} {n : ℕ}

lemma weighted_step [NeZero q] (χ : DirichletCharacter ℂ q) (hu : 1 ≤ U)
    (ht : Tracks χ α U d 1 B) (he : tailSquares χ U d ≤ b*(Real.log U)^2)
    (hw : ∀ k ∈ range (U+1), w k ∈ Set.Icc (0:ℝ) 1)
    (hx : ∑ k ∈ range (U+1), w k = x) :
    ∑ k ∈ range (U+1), w k * ‖logDeriv (twL χ d) 1 + primePoly χ k d 1‖ ≤
      rootCost U α B b x := by
  let T := range (U+1)
  let P := fun k => primePoly χ k d 1
  let f := fun k => ‖P U - P k‖
  let z := logDeriv (twL χ d) 1
  have hg : ‖z + P U‖ ≤ B / (U:ℝ)^α := by
    rw [le_div_iff₀ (by positivity : 0 < (U:ℝ)^α),mul_comm]
    exact ht.approx_log
  have hv (k : ℕ) : ‖z + P k‖ ≤ B / (U:ℝ)^α + f k := by
    have h := norm_sub_le (z+P U) (P U-P k)
    rw [show z+P U - (P U - P k) = z+P k by ring] at h
    exact h.trans (add_le_add hg le_rfl)
  have hw' : ∑ k ∈ T, w k ^ 2 ≤ x := by
    rw [←hx]
    exact sum_le_sum fun k hk => by
      obtain ⟨h₁,h₂⟩ := hw k hk
      rw [sq]
      exact mul_le_of_le_one_right h₁ h₂
  have hx0 : 0 ≤ x := (sum_nonneg (fun _ _ => sq_nonneg _)).trans hw'
  have hy : (∑ k ∈ T, w k * f k)^2 ≤ x * (b*(Real.log U)^2) :=
    (sum_mul_sq_le_sq_mul_sq T w f).trans
      (mul_le_mul hw' he (sum_nonneg fun _ _ => sq_nonneg _) hx0)
  have hz := (Real.le_sqrt_of_sq_le hy)
  rw [Real.sqrt_mul hx0,Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (Real.log_nonneg (by exact_mod_cast hu)),←mul_assoc] at hz
  refine (sum_le_sum (s:=T) (fun k hk => mul_le_mul_of_nonneg_left (hv k) (hw k hk).1)).trans ?_
  simp only [mul_add,sum_add_distrib,←Finset.sum_mul]
  exact add_le_add (by rw [show ∑ k ∈ T, w k = x from hx]) hz

theorem weighted_projection [NeZero q] [Fact d.Prime]
    (hq : q ≤ U) (hd : d ∈ fullWindow ε U)
    (h : ∀ χ : DirichletCharacter ℂ q, Tracks χ α U d 1 B ∧
      tailSquares χ U d ≤ b*(Real.log U)^2)
    (hw : ∀ k ∈ range (U+1), w k ∈ Set.Icc (0:ℝ) 1)
    (hx : ∑ k ∈ range (U+1), w k = x) :
    ∑ k ∈ range (U+1), w k * ‖residualG d q k 1‖ ≤ rootCost U α B b x := by
  have hu := (NeZero.one_le (n:=q)).trans hq
  apply (sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (residual_norm hq hd k 1) (hw k hk).1)).trans
  simp only [mul_left_comm (b:=(q.totient:ℝ)⁻¹),←mul_sum]
  simp only [mul_sum (s:=univ)]
  rw [sum_comm (s:=range (U+1)),←totient_avg q (B:=rootCost U α B b x)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun χ _ =>
    weighted_step χ hu (h χ).1 (h χ).2 hw hx)) (by positivity)

lemma rootCost_le {y : ℝ} (hB : 0 ≤ B) (hu : 1 ≤ U) (hx : 0 ≤ y)
    (hy : y ≤ (U:ℝ)^(2*α)) :
    rootCost U α B b y ≤ Real.sqrt y * (B + Real.sqrt b * Real.log U) := by
  have hs : Real.sqrt y ≤ (U:ℝ)^α := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [←Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,mul_comm α]
    exact hy
  unfold rootCost
  rw [mul_add,←mul_assoc (Real.sqrt y) (Real.sqrt b)]
  refine add_le_add ?_ le_rfl
  rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < (U:ℝ)^α)]
  calc
    _ = Real.sqrt y * Real.sqrt y * B := by rw [Real.mul_self_sqrt hx]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
      (Real.sqrt_nonneg _)) hB).trans_eq (by ring)

def lastWeight (n : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (if k ≤ n then 1 else 0) - (if k = n then (n:ℝ)+1-x else 0)

lemma lastWeight_ok (hx : (n:ℝ) ≤ x) (hy : x ≤ (n:ℝ)+1) (k : ℕ) :
    lastWeight n x k ∈ Set.Icc (0:ℝ) 1 := by
  unfold lastWeight
  by_cases h : k = n
  · subst k
    rw [ite_eq_left (le_refl _),ite_eq_left rfl,Set.mem_Icc]
    constructor <;> linarith
  rw [ite_eq_right h,sub_zero]
  split <;> simp

lemma lastWeight_eval (hn : n ≤ U) (f : ℕ → ℝ) :
    ∑ k ∈ range (U+1), lastWeight n x k * f k =
      ∑ k ∈ range (n+1), f k - ((n:ℝ)+1-x)*f n := by
  have hm : n ∈ range (U+1) := mem_range.mpr (Nat.lt_succ_of_le hn)
  have hf : (range (U+1)).filter (fun k => k ≤ n) = range (n+1) := by
    ext k; simp only [mem_filter,mem_range];omega
  simp only [lastWeight,sub_mul,sum_sub_distrib,ite_mul,zero_mul,one_mul,←sum_filter,
    hf,filter_eq' _ n,ite_eq_left hm,sum_singleton]

lemma lastWeight_total (hn : n ≤ U) : ∑ k ∈ range (U+1), lastWeight n x k = x := by
  have h := lastWeight_eval (x:=x) hn (fun _ => 1)
  simp only [mul_one,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  linarith

theorem real_slope_identity [NeZero q] [Fact d.Prime] (hn : 1 ≤ n) (hU : n ≤ U)
    (hx : (n:ℝ) ≤ x) (hy : x ≤ (n:ℝ)+1) :
    x * (primeRem d q x - baseRem q x) =
      -(∑ k ∈ range (U+1), lastWeight n x k * (residualG d q k 1).re) := by
  have h0 : (residualG d q 0 1).re = (Gq d q 1 - baseG q 1).re := by
    simp [residualG,classPoly]
  have hr : range (n+1) = insert 0 (Ioc 0 n) := by ext;simp
  have hs : pref (stepGap d q) n = -∑ k ∈ Ioc 0 n, (residualG d q k 1).re := by
    rw [pref,←sum_neg_distrib]
    exact sum_congr rfl fun k hk => step_exact d q (mem_Ioc.mp hk).1
  rw [real_join d q hn hx hy,lastWeight_eval hU,hr,sum_insert (by simp),h0,hs,
    step_exact d q hn]
  ring

theorem real_endpoint [NeZero q] [Fact d.Prime]
    (hq : q ≤ U) (hd : d ∈ fullWindow ε U)
    (h : ∀ χ : DirichletCharacter ℂ q, Tracks χ α U d 1 B ∧
      tailSquares χ U d ≤ b*(Real.log U)^2)
    (hx : 1 ≤ x) (hy : x ≤ (U:ℝ)+1) :
    |x * (primeRem d q x - baseRem q x)| ≤ rootCost U α B b x := by
  have hu := (NeZero.one_le (n:=q)).trans hq
  obtain ⟨n,hn,hnU,hlo,hhi⟩ := floor_cell hu hx hy
  have hw (k : ℕ) (_ : k ∈ range (U+1)) := lastWeight_ok hlo hhi k
  rw [real_slope_identity hn hnU hlo hhi,abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (weighted_projection hq hd h hw (lastWeight_total hnU))
  refine sum_le_sum fun k hk => ?_
  rw [abs_mul,abs_of_nonneg (hw k hk).1]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (hw k hk).1

theorem volume_endpoint [NeZero q] [Fact d.Prime]
    (hq : q ≤ U) (hd : d ∈ fullWindow ε U)
    (h : ∀ χ : DirichletCharacter ℂ q, Tracks χ α U d 1 B ∧
      tailSquares χ U d ≤ b*(Real.log U)^2)
    (hn : n ≤ U) :
    |DiscreteZL.Lift.volume d q n - baseVolume q n| ≤ rootCost U α B b n := by
  let w := fun k : ℕ => if k ∈ Ioc 0 n then (1:ℝ) else 0
  have hw (k : ℕ) (_ : k ∈ range (U+1)) : w k ∈ Set.Icc (0:ℝ) 1 := by
    unfold w;split <;> simp
  have ht : (range (U+1)).filter (fun k => k ∈ Ioc 0 n) = Ioc 0 n := by
    ext k;simp only [mem_filter,mem_range,mem_Ioc];omega
  have he : ∑ k ∈ range (U+1), w k = n := by
    simp only [w,←sum_filter,ht,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.sub_zero]
  have hp := weighted_projection hq hd h hw he
  simp only [w,ite_mul,one_mul,zero_mul,←sum_filter,ht] at hp
  rw [volume_exact,pref]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ hp
  refine sum_le_sum fun k hk => ?_
  rw [step_exact d q (mem_Ioc.mp hk).1,abs_neg]
  exact Complex.abs_re_le_norm _

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLengthV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
variable {p η : ℝ} {V : ℕ}

def ahead (p : ℝ) (U : ℕ) := ⌊(U:ℝ)^p⌋₊

lemma ahead_le (U : ℕ) (p : ℝ) : (ahead p U : ℝ) ≤ (U:ℝ)^p :=
  Nat.floor_le (by positivity)

lemma le_ahead (hu : 1 ≤ U) (hp : 1 ≤ p) : U ≤ ahead p U :=
  Nat.le_floor (Real.self_le_rpow_of_one_le (by exact_mod_cast hu) hp)

lemma ahead_tendsto (hp : 1 ≤ p) : Tendsto (ahead p) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N] with U h h'
  exact h'.trans (le_ahead h hp)

lemma exponent_choice (he : 0 < ε) :
    ∃ p η : ℝ, 1 < p ∧ 0 < η ∧ p*(2+η) = 2+ε ∧ p+1 ≤ 2+ε := by
  let p := 1+ε/4
  have hp : 1 < p := by unfold p;linarith
  have h : 0 < p := by linarith
  refine ⟨p,(2+ε)/p-2,hp,?_,?_,by unfold p; linarith⟩
  · rw [sub_pos,lt_div_iff₀ h]; unfold p;linarith
  · field_simp;ring

lemma ahead_room (hp : 1 ≤ p) (ha : 0 < α) (ha' : α < 1/2) (hh : 1 < p*(2*α)) :
    ∀ᶠ U : ℕ in atTop, (U:ℝ)+1 ≤ (ahead p U:ℝ)^(2*α) := by
  have ht : Tendsto (fun U : ℕ => (U:ℝ)^(p*(2*α)-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hh)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 4),eventually_ge_atTop 1] with U h4 hu
  have h0 : (0:ℝ) < U := by positivity
  have h1 : (1:ℝ) ≤ U := by exact_mod_cast hu
  have hv : (1:ℝ) ≤ ahead p U := by exact_mod_cast hu.trans (le_ahead hu hp)
  have htwo : (U:ℝ)^p ≤ 2*(ahead p U:ℝ) := by
    have := Nat.lt_floor_add_one ((U:ℝ)^p)
    unfold ahead at *
    linarith
  have h1' := mul_le_mul_of_nonneg_right h4 h0.le
  change 4*(U:ℝ) ≤ (U:ℝ)^(p*(2*α)-1) * (U:ℝ) at h1'
  rw [←Real.rpow_add_one h0.ne',sub_add_cancel,Real.rpow_mul h0.le] at h1'
  have h2 := h1'.trans (Real.rpow_le_rpow (by positivity) htwo (by positivity : 0 ≤ 2*α))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)] at h2
  have h3 : (2:ℝ)^(2*α) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 2*α ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  linarith only [h2.trans (mul_le_mul_of_nonneg_right h3
    (by positivity : 0 ≤ (ahead p U:ℝ)^(2*α))),h1]

lemma upper_round (hu : 1 ≤ U) (hp : 1 ≤ p) {r : ℝ} (hr : 1 ≤ r) :
    (U:ℝ)^(p*r) - (ahead p U:ℝ)^r ≤ r * ((U:ℝ)^(p*r) / U) := by
  have h₀ : (0:ℝ) < U := by positivity
  have h₁ : (1:ℝ) ≤ U := by exact_mod_cast hu
  have ha := Real.self_le_rpow_of_one_le h₁ hp
  have ht : -1 ≤ -((U:ℝ)⁻¹) := neg_le_neg (inv_le_one_of_one_le₀ h₁)
  have hm : (U:ℝ)^p * (1 + -((U:ℝ)⁻¹)) ≤ (ahead p U:ℝ) := by
    have hle : 1 ≤ (U:ℝ)^p * (U:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ h₀,one_mul];exact ha
    rw [mul_add,mul_one,mul_neg]
    unfold ahead
    linarith only [hle,Nat.lt_floor_add_one ((U:ℝ)^p)]
  have hnn : 0 ≤ 1 + -((U:ℝ)⁻¹) := by linarith
  have he := Real.rpow_le_rpow (mul_nonneg (by positivity) hnn) hm
    (show 0 ≤ r by linarith)
  rw [Real.mul_rpow (by positivity) hnn,←Real.rpow_mul h₀.le] at he
  have hg := (mul_le_mul_of_nonneg_left (one_add_mul_self_le_rpow_one_add ht hr)
    (by positivity : 0 ≤ (U:ℝ)^(p*r))).trans he
  rw [div_eq_mul_inv]
  linarith only [hg]

lemma ahead_high (hη : 0 < η) (he : p*(2+η)=2+ε) (U : ℕ) :
    (ahead p U:ℝ)^(2+η) ≤ (U:ℝ)^(2+ε) := by
  rw [←he,Real.rpow_mul (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (ahead_le U p) (by positivity)

lemma ahead_subset (hu : 1 ≤ U) (hp : 1 ≤ p) (hη : 0 < η) (he : p*(2+η)=2+ε) :
    fullWindow η (ahead p U) ⊆ fullWindow ε U := by
  intro d hd
  obtain ⟨hd',hi,pr,hc⟩ := in_full.mp hd
  exact in_full.mpr ⟨(le_ahead hu hp).trans_lt hd',hi.trans (ahead_high hη he U),pr,hc⟩

theorem loss_count (hu : 1 ≤ U) (hp : 1 ≤ p) (hη : 0 < η) (he : p*(2+η)=2+ε)
    (hle : p+1 ≤ 2+ε) :
    ((fullWindow ε U \ fullWindow η (ahead p U)).card:ℝ) ≤
      (4+η)*((U:ℝ)^(2+ε)/U) := by
  let V := ahead p U
  let X := (U:ℝ)^(2+ε)
  let Y := (V:ℝ)^(2+η)
  have h₀ : (0:ℝ) < U := by positivity
  have h₁ : (1:ℝ) ≤ U := by exact_mod_cast hu
  have hv : (V:ℝ) ≤ X / U := by
    unfold X
    rw [le_div_iff₀ h₀]
    exact (mul_le_mul_of_nonneg_right (ahead_le U p) h₀.le).trans
      ((Real.rpow_add_one h₀.ne' p).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le h₁ hle))
  have hh : (1:ℝ) ≤ V := by exact_mod_cast hu.trans (le_ahead hu hp)
  have hxy : Y ≤ X := ahead_high hη he U
  have hsub : fullWindow ε U \ fullWindow η V ⊆
      Ioc 0 V ∪ Ioc ⌊Y⌋₊ ⌊X⌋₊ := by
    intro d hd
    obtain ⟨hd0,hneg⟩ := mem_sdiff.mp hd
    obtain ⟨_,hx,hpr,hc⟩ := in_full.mp hd0
    rcases le_or_gt d V with h|h
    · exact mem_union.mpr (.inl (mem_Ioc.mpr ⟨hpr.pos,h⟩))
    have h' : ⌊Y⌋₊ < d := lt_of_not_ge (fun hle' => hneg
      (in_full.mpr ⟨h,(Nat.le_floor_iff (by positivity)).mp hle',hpr,hc⟩))
    exact mem_union.mpr (.inr (mem_Ioc.mpr ⟨h',Nat.le_floor hx⟩))
  have hu' := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero] at hu'
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hu'
  rw [Nat.cast_add,Nat.cast_sub (Nat.floor_mono hxy)] at hc
  have ht : X - Y ≤ (2+η) * (X/U) := by
    unfold X Y V
    rw [←he]
    exact upper_round hu hp (by linarith : 1 ≤ 2+η)
  apply hc.trans
  change _ ≤ (4+η)*(X/U)
  have hfl := Nat.floor_le (show 0 ≤ X by unfold X;positivity)
  linarith only [hv,hh,ht,hfl,Nat.lt_floor_add_one Y]

theorem small_loss (hp : 1 ≤ p) (hη : 0 < η) (he : p*(2+η)=2+ε)
    (hle : p+1 ≤ 2+ε) {L : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∀ᶠ U : ℕ in atTop,
      (U:ℝ)^(2+ε) ≤ (fullWindow ε U).card * (L * Real.log U) →
      (1-δ) * (fullWindow ε U).card ≤ ((fullWindow η (ahead p U)).card:ℝ) := by
  have ht := Real.isLittleO_log_id_atTop.bound (show 0 < δ / ((4+η)*L) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,eventually_ge_atTop 1]
    with U h hu
  intro hD
  have h₀ : (0:ℝ) < U := by positivity
  have hlog := Real.log_nonneg (by exact_mod_cast hu : (1:ℝ) ≤ U)
  simp only [id,Real.norm_eq_abs,abs_of_nonneg h₀.le,abs_of_nonneg hlog] at h
  have hc : (4+η) * (L * Real.log U) ≤ δ*(U:ℝ) := by
    rw [div_mul_eq_mul_div] at h
    linarith only [(le_div_iff₀ (by positivity : 0 < (4+η)*L)).mp h]
  have hl := loss_count hu hp hη he hle
  have hl' : ((fullWindow ε U \ fullWindow η (ahead p U)).card:ℝ) ≤
      δ*(fullWindow ε U).card := by
    apply hl.trans
    rw [←mul_div_assoc,div_le_iff₀ h₀]
    apply (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 4+η)).trans
    exact le_trans (le_of_eq (by ring : (4+η) * ((fullWindow ε U).card *
      (L*Real.log U)) = (fullWindow ε U).card * ((4+η)*(L*Real.log U))))
      ((mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq (by ring))
  have hc' : ((fullWindow ε U).card:ℝ) ≤
      (fullWindow ε U \ fullWindow η (ahead p U)).card +
      ((fullWindow η (ahead p U)).card:ℝ) := by exact_mod_cast card_le_card_sdiff_add_card
  linarith only [hl',hc']

lemma retained {X Y Z δ : ℝ} (hd : δ < 1) (hx : 0 ≤ X)
    (hy : (1-δ/2)*X ≤ Y) (hz : (1-δ/2)*Y ≤ Z) :
    (1-δ)*X ≤ Z := by
  apply le_trans _ ((mul_le_mul_of_nonneg_left hy
    (by linarith : 0 ≤ 1-δ/2)).trans hz)
  nlinarith only [mul_nonneg (sq_nonneg δ) hx]

lemma transfer_supply {S : Finset ℕ} {L : ℝ}
    (hu : 1 ≤ U) (hd : δ < 1) (hL : 0 < L)
    (hD : (U:ℝ)^(2+ε) ≤ (fullWindow ε U).card * (L*Real.log U))
    (hs : (1-δ)*(fullWindow ε U).card ≤ (S.card:ℝ)) :
    (U:ℝ)^(2+ε) ≤ S.card * (L/(1-δ)*Real.log U) := by
  have hδ := sub_pos.mpr hd
  have hl := Real.log_nonneg (by exact_mod_cast hu : (1:ℝ) ≤ U)
  apply hD.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ L/(1-δ)*Real.log U))
  exact le_of_eq (by field_simp)

lemma reserve (hp : 1 < p) (hb : 1/2 < β) :
    ∃ α : ℝ, 0 < α ∧ α < 1/2 ∧ 1 < β+α ∧ 1 < p*(2*α) := by
  have hp' : 0 < 2*p := by linarith
  obtain ⟨α,h,h'⟩ := exists_between (show max (1-β) (1/(2*p)) < 1/2 by
    rw [max_lt_iff,div_lt_iff₀ hp'];constructor <;> linarith)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp h
  exact ⟨α,(by positivity : 0 < 1/(2*p)).trans h2,h',by linarith,
    by linarith only [(div_lt_iff₀ hp').mp h2]⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveReachV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open DiscreteZL DiscreteZL.Lift
variable {p η x : ℝ} {V : ℕ}

def SquareInputs (Q : ℕ) (α : ℝ) (V d : ℕ) (b : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ χ : DirichletCharacter ℂ q,
    Within χ α {1} V d b ∧ tailSquares χ V d ≤ b*(Real.log V)^2

theorem square_inputs (Q : ℕ) (he : 0 < η) (hα : 0 < α) (ha : α < 1/2) :
    MeanControl η (SquareInputs Q α) := by
  let P := fun (i : Fin Q) (V d : ℕ) (b : ℝ) =>
    ∀ χ : DirichletCharacter ℂ (i.val+1),
      Within χ α {1} V d b ∧ tailSquares χ V d ≤ b*(Real.log V)^2
  have h : ∀ i, MeanControl η (P i) := by
    intro i
    refine MeanControl.finite (P:=fun (χ : DirichletCharacter ℂ (i.val+1)) V d b =>
      Within χ α {1} V d b ∧ tailSquares χ V d ≤ b*(Real.log V)^2) ?_
    intro χ
    have h1 := within_mean χ he hα (isCompact_singleton (x:=(1:ℂ)))
      (by intro s h;simp only [Set.mem_singleton_iff] at h;rw [h,Complex.one_re]; linarith)
    exact h1.pair (square_control χ he)
  apply (MeanControl.finite h).mono
  apply Eventually.of_forall
  intro V d _ b _ ht q hq hq'
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ i => exact ht ⟨i,by omega⟩

lemma MeanControl.good {P : ℕ → ℕ → ℝ → Prop} (h : MeanControl η P) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ V : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ fullWindow η V ∧
      (1-δ)*(fullWindow η V).card ≤ (S.card:ℝ) ∧ ∀ d ∈ S, P V d b := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B/δ,by positivity,?_⟩
  filter_upwards [h] with V hv
  obtain ⟨c,hc,hc'⟩ := hv
  let D := fullWindow η V
  let X := D.filter fun d => B/δ < c d
  let S := D \ X
  refine ⟨S,sdiff_subset,?_,?_⟩
  · have he : (X.card:ℝ) ≤ δ * D.card := excessive c (fun d hd => (hc' d hd).1) hδ hc
    have hh : (D.card:ℝ) ≤ (S.card:ℝ) + X.card := by exact_mod_cast
      (card_le_card_sdiff_add_card (s:=D) (t:=X))
    change (1-δ)*D.card ≤ (S.card:ℝ)
    linarith only [he,hh]
  · intro d hd
    obtain ⟨hd',hnd⟩ := mem_sdiff.mp hd
    exact (hc' d hd').2 _ (le_of_not_gt (fun h' => hnd (mem_filter.mpr ⟨hd',h'⟩)))

lemma reach_price (hp : 1 ≤ p) (hu : 1 ≤ U) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (h : x ≤ (ahead p U:ℝ)^(2*α)) :
    rootCost (ahead p U) α B b x ≤
      (B + Real.sqrt b * p) * (1 + Real.log U) * Real.sqrt x := by
  have hv := hu.trans (le_ahead hu hp)
  have hl := Real.log_le_log (by positivity : 0 < (ahead p U:ℝ)) (ahead_le U p)
  rw [Real.log_rpow (by positivity : (0:ℝ) < U)] at hl
  have h₀ := Real.log_nonneg (by exact_mod_cast hu : (1:ℝ) ≤ U)
  apply (rootCost_le hB hv hx h).trans
  rw [mul_comm (Real.sqrt x)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hp' : 0 ≤ p := by linarith
  linarith only [mul_nonneg hB h₀,mul_nonneg (Real.sqrt_nonneg b) hp',
    mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg b)]

theorem reach [NeZero q] [Fact d.Prime]
    (hp : 1 ≤ p) (hu : 1 ≤ U) (hq : q ≤ Q) (hQ : Q ≤ U)
    (hd : d ∈ fullWindow η (ahead p U)) (hb : 0 ≤ b)
    (h1 : 2*b ≤ (ahead p U:ℝ)^α) (hr : (U:ℝ)+1 ≤ (ahead p U:ℝ)^(2*α))
    (h : SquareInputs Q α (ahead p U) d b) :
    Endpoint q U d (charge b + Real.sqrt b * p) := by
  have huv := le_ahead hu hp
  have hv := hq.trans (hQ.trans huv)
  have hB : 0 ≤ charge b := le_trans (by positivity) (charge_bounds hb).1
  have ht (χ : DirichletCharacter ℂ q) :=
    And.intro (within_tracks χ hv hd hb h1 (h q hq χ).1 (Set.mem_singleton (1:ℂ)))
      (h q hq χ).2
  constructor
  · intro x hx hy
    have hv' := Nat.cast_le (α:=ℝ) |>.mpr huv
    exact (real_endpoint hv hd ht hx (by linarith)).trans
      (reach_price hp hu hB (by linarith) (hy.trans hr))
  · intro n hn
    have hv' := Nat.cast_le (α:=ℝ) |>.mpr hn
    exact (volume_endpoint hv hd ht (hn.trans huv)).trans
      (reach_price hp hu hB (Nat.cast_nonneg _) (by linarith))

theorem endpoint_density (Q : ℕ) (he : 0 < ε) (hδ : 0 < δ) (hd' : δ < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ U : ℕ in atTop, ∃ S : Finset ℕ,
      S ⊆ fullWindow ε U ∧ (1-δ)*(fullWindow ε U).card ≤ (S.card:ℝ) ∧
      ∀ d ∈ S, ∀ [Fact d.Prime], ∀ (q : ℕ) [NeZero q], q ≤ Q → Endpoint q U d A := by
  obtain ⟨p,η,hp,hη,hprod,hle⟩ := exponent_choice he
  obtain ⟨α,hα,ha,_,hpα⟩ := reserve hp (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨b,hb,ht⟩ := (square_inputs Q hη hα ha).good (half_pos hδ)
  obtain ⟨_,L,_,hL,hF⟩ := full_mean he
  have ht' := ahead_tendsto hp.le
  have hp' : 0 < p := by linarith
  have hB : 0 < charge b := lt_of_lt_of_le (by positivity) (charge_bounds hb).1
  refine ⟨charge b + Real.sqrt b * p,by positivity,?_⟩
  filter_upwards [hF,small_loss hp.le hη hprod hle hL (half_pos hδ),
    ahead_room hp.le hα ha hpα, ht'.eventually ht,ht'.eventually (late_power hα b),
    eventually_ge_atTop 1,eventually_ge_atTop Q] with U hU hl hr h ht0 hu hQ
  obtain ⟨S,hS,hcard,hw⟩ := h
  refine ⟨S,Subset.trans hS (ahead_subset hu hp.le hη hprod),
    retained hd' (Nat.cast_nonneg _) (hl hU.2.1) hcard,?_⟩
  intro d hd hP q hq hq'
  exact reach hp.le hu hq' hQ (hS hd) hb ht0 hr (hw d hd)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveArithmeticV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open DiscreteZL DiscreteZL.Lift
open scoped Complex
variable {σ H : ℝ}

lemma at_levels (hd : d ∈ fullWindow ε U) [Fact d.Prime]
    {A V : ℝ} (h : ∀ (q : ℕ) [NeZero q], q ≤ Q →
      AtLevel q (box σ H) β γ U d A V) : multiLevel Q ε σ H U d := by
  obtain ⟨hl,hh,_,hr⟩ := in_full.mp hd
  refine ⟨inferInstance,hl,hh,hr,?_⟩
  intro q hq hq' s hs hi
  rcases le_total s.re 1 with h₁|h₁
  · exact (h q hq').noZeros s (Complex.mem_reProdIm.mpr ⟨⟨hs,h₁⟩,abs_le.mp hi⟩)
  · exact fun _ => entL_ne_zero _ h₁

lemma dense_inter {S T D : Finset ℕ} (hs : S ⊆ D) (ht : T ⊆ D)
    (h₁ : (1-δ/2)*D.card ≤ (S.card:ℝ)) (h₂ : (1-δ/2)*D.card ≤ (T.card:ℝ)) :
    (1-δ)*D.card ≤ ((S ∩ T).card:ℝ) := by
  have h : (S.card:ℝ) + T.card ≤ (D.card:ℝ) + (S ∩ T).card := by
    have h' : S.card + T.card ≤ D.card + (S ∩ T).card := by
      rw [←card_union_add_card_inter]
      exact Nat.add_le_add_right (card_le_card (union_subset hs ht)) _
    exact_mod_cast h'
  linarith

theorem quadratic_arithmetic (he : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
    ∀ (Q : ℕ) (σ H β γ : ℝ), 1/2 < β → 0 < γ → γ < σ-1/2 →
      ∃ A B V : ℝ, 0 < A ∧ 0 < B ∧ 0 ≤ V ∧
      ∀ᶠ U : ℕ in atTop, ∀ (ι : Type*) (I : Finset ι)
        (T : Finset ℕ) (a : ι → ℕ → ℂ), packetSupport T U →
        ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ fullWindow ε U ∧
          (1-δ) * (fullWindow ε U).card ≤ (S.card:ℝ) ∧
          (U:ℝ)^(2+ε) ≤ S.card * (L * Real.log U) ∧
          ∀ d ∈ S, multiLevel Q ε σ H U d ∧ rows I T a d ≤ C * packetMass I T a ∧
            ∀ [Fact d.Prime], ∀ (q : ℕ) [NeZero q], q ≤ Q →
              AtLevel q (box σ H) β γ U d B V ∧ Endpoint q U d A := by
  obtain ⟨C,_,hC,_,hK⟩ := quadratic_compact he (half_pos hδ) (by linarith)
  obtain ⟨_,L,_,hL,hF⟩ := full_mean he
  have hp := sub_pos.mpr hδ'
  refine ⟨C,L/(1-δ),hC,by positivity,?_⟩
  intro Q σ H β γ hb hg hs
  have hbox : IsCompact (box σ H) := isCompact_Icc.reProdIm isCompact_Icc
  have hleft (s : ℂ) (h : s ∈ box σ H) : γ < s.re - 1/2 :=
    hs.trans_le (sub_le_sub_right (Complex.mem_reProdIm.mp h).1.1 _)
  obtain ⟨B,V,hB,hV,hT⟩ := hK Q _ β γ hb hg hbox hleft
  obtain ⟨A,hA,hE⟩ := endpoint_density Q he (half_pos hδ) (by linarith)
  refine ⟨A,B,V,hA,hB,hV,?_⟩
  filter_upwards [hT,hE,hF,eventually_ge_atTop 1] with U hU hw hD hu
  intro ι I T a ht
  obtain ⟨S,_,hS,hs,_,h⟩ := hU ι I T a ht
  obtain ⟨Y,hY,hy,h'⟩ := hw
  have hc := dense_inter hS hY hs hy
  have hd : 0 < ((fullWindow ε U).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hD.1)
  have ht' : (S ∩ Y).Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hp hd).trans_le hc))
  refine ⟨S ∩ Y,ht',Subset.trans inter_subset_left hS,hc,
    transfer_supply hu hδ' hL hD.2.1 hc,?_⟩
  intro d hmem
  obtain ⟨hd₁,hd₂⟩ := mem_inter.mp hmem
  obtain ⟨hr,hp',ha⟩ := h d hd₁
  let _ : Fact d.Prime := hp'
  exact ⟨at_levels (hS hd₁) ha,hr,fun q _ hq => ⟨ha q hq,h' d hd₂ q hq⟩⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveBlocksV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open ArithmeticFunction
open scoped LSeries.notation
variable {m n j l : ℕ} {c : ℕ → ℂ}

def tileNo (l n : ℕ) := (n-1) / l

def tileEnd (l j : ℕ) := (j+1)*l

lemma tile_iff (hl : 0 < l) (hn : 0 < n) :
    tileNo l n = j ↔ j*l < n ∧ n ≤ tileEnd l j := by
  unfold tileNo tileEnd
  have h₁ := Nat.le_div_iff_mul_le (x:=j) (y:=n-1) hl
  have h₂ := Nat.div_lt_iff_lt_mul (x:=n-1) (y:=j+1) hl
  omega

def tile (c : ℕ → ℂ) (l j n : ℕ) : ℂ :=
  if tileNo l n = j then c n / (Real.sqrt (tileEnd l j) : ℝ) else 0

def Major (c : ℕ → ℂ) : Prop := ∀ n, ‖c n‖ ≤ Λ n

lemma pair_normalize {k : ℕ} (hm : 0 < m) (hn : 0 < n) (hmk : m ≤ k) (hnk : n ≤ k) :
    Λ m * Λ n / k ≤ ((min m n : ℕ):ℝ) * (harmΛ m * harmΛ n) := by
  have hm' : (0:ℝ) < m := by positivity
  have hn' : (0:ℝ) < n := by positivity
  have ha : 0 ≤ Λ m * Λ n := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  unfold harmΛ
  rcases le_total m n with h|h
  · rw [min_eq_left h]
    apply (div_le_div_of_nonneg_left ha hn' (Nat.cast_le.mpr hnk)).trans_eq
    field_simp
  · rw [min_eq_right h]
    apply (div_le_div_of_nonneg_left ha hm' (Nat.cast_le.mpr hmk)).trans_eq
    field_simp

lemma tile_cost (hc : Major c) (hl : 0 < l)
    (hm : m ∈ Ioc 0 U) (hn : n ∈ Ioc 0 U) (he : oddCore m = oddCore n) :
    ∑ j ∈ range (U+1), ‖tile c l j m‖ * ‖tile c l j n‖ ≤ pricePair m n := by
  obtain ⟨hm₀,hmU⟩ := mem_Ioc.mp hm
  have hn₀ := (mem_Ioc.mp hn).1
  have hi : tileNo l m ∈ range (U+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans
      ((Nat.sub_le _ _).trans hmU)))
  rw [sum_eq_single_of_mem (tileNo l m) hi (fun j _ hj => by
    simp only [tile,ite_eq_right (Ne.symm hj),norm_zero,zero_mul])]
  by_cases he' : tileNo l n = tileNo l m
  · have hmk := ((tile_iff hl hm₀).mp (rfl : tileNo l m = tileNo l m)).2
    have hnk := ((tile_iff hl hn₀).mp he').2
    simp only [tile,he',↓reduceIte,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),div_mul_div_comm,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    refine le_trans ?_ ((pair_normalize hm₀ hn₀ hmk hnk).trans (min_price hm₀ hn₀ he))
    exact div_le_div_of_nonneg_right (mul_le_mul (hc m) (hc n)
      (norm_nonneg _) vonMangoldt_nonneg) (Nat.cast_nonneg _)
  · rw [tile,tile,ite_eq_right he',norm_zero,mul_zero]
    exact pricePair_nonneg _ _

theorem blocks_mass (hc : Major c) (U : ℕ) (hl : 0 < l) :
    packetMass (range (U+1)) (Ioc 0 U) (tile c l) ≤ 13*(Real.log U)^2 :=
  integrated_packet _ _ _ (fun _ hm _ hn => tile_cost hc hl hm hn)

def blocks (c : ℕ → ℂ) (l U d : ℕ) : ℝ :=
  rows (range (U+1)) (Ioc 0 U) (tile c l) d

lemma blocks_nn (c : ℕ → ℂ) (l U d : ℕ) : 0 ≤ blocks c l U d :=
  by unfold blocks rows; exact sum_nonneg fun _ _ => sq_nonneg _

theorem blocks_mean {C : ℝ} {D : Finset ℕ} (hc : Major c) (hl : 0 < l)
    (hC : 0 ≤ C) (h : RowMean U D C) :
    ∑ d ∈ D, blocks c l U d ≤ D.card * (C * (13 * (Real.log U)^2)) :=
  (h.many (range (U+1)) (tile c l)
    (interval_packets fun _ hn => mem_Ioc.mp hn)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (blocks_mass hc U hl) hC) (Nat.cast_nonneg _))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSievePartialV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open ArithmeticFunction
open scoped LSeries.notation
variable {m n j l : ℕ} {c : ℕ → ℂ}

def signedSum (c : ℕ → ℂ) (d n : ℕ) := ∑ i ∈ Ioc 0 n, c i * (symbol d i : ℂ)

def down (n l : ℕ) := n / l * l

lemma tileInterval (hl : 0 < l) (hj : tileEnd l j ≤ U) :
    ((Ioc 0 U).filter (fun k => tileNo l k = j)) = Ioc (j*l) (tileEnd l j) := by
  ext k
  simp only [mem_filter,mem_Ioc]
  constructor
  · exact fun h => (tile_iff hl h.1.1).mp h.2
  · intro h
    have hk := lt_of_le_of_lt (Nat.zero_le _) h.1
    exact ⟨⟨hk,h.2.trans hj⟩,(tile_iff hl hk).mpr h⟩

lemma tilePartial (c : ℕ → ℂ) (d : ℕ) (hl : 0 < l) (hj : tileEnd l j ≤ U) :
    signedSum c d (tileEnd l j) - signedSum c d (j*l) =
      (Real.sqrt (tileEnd l j) : ℂ) *
        ∑ i ∈ Ioc 0 U, tile c l j i * (symbol d i : ℂ) := by
  have hpos : 0 < tileEnd l j := Nat.mul_pos (by omega) hl
  have hz : (Real.sqrt (tileEnd l j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  have he : j*l ≤ tileEnd l j := Nat.mul_le_mul_right _ (Nat.le_succ j)
  unfold signedSum
  rw [←sum_Ioc_consecutive _ (Nat.zero_le _) he,add_sub_cancel_left,
    ←tileInterval hl hj,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : tileNo l i = j
  · rw [tile,ite_eq_left hi,ite_eq_left hi,←mul_assoc,mul_div_cancel₀ _ hz]
  · simp only [tile,ite_eq_right hi,zero_mul,mul_zero]

lemma tileBound (c : ℕ → ℂ) (d : ℕ) (hl : 0 < l) (hj : tileEnd l j ≤ n) (hn : n ≤ U) :
    ‖signedSum c d (tileEnd l j) - signedSum c d (j*l)‖^2 ≤ n * blocks c l U d := by
  have hi : j ∈ range (U+1) := by
    have : j+1 ≤ tileEnd l j := Nat.le_mul_of_pos_right _ hl
    rw [mem_range]; omega
  have hp : ‖∑ i ∈ Ioc 0 U, tile c l j i * (symbol d i : ℂ)‖^2 ≤ blocks c l U d := by
    unfold blocks rows
    exact single_le_sum (f:=fun j => ‖∑ i ∈ Ioc 0 U, tile c l j i * (symbol d i : ℂ)‖^2)
      (fun _ _ => sq_nonneg _) hi
  rw [tilePartial c d hl (hj.trans hn),norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul (Nat.cast_le.mpr hj) hp (sq_nonneg _) (Nat.cast_nonneg _)

lemma stepBound (c : ℕ → ℂ) (d : ℕ) (hl : 0 < l) (hn : n ≤ U) :
    ‖signedSum c d (down n l) - signedSum c d (down n (l*2))‖^2 ≤ n * blocks c l U d := by
  let i := n/l/2*2
  have hi : down n (l*2) = i*l := by
    unfold down i
    rw [Nat.div_div_eq_div_mul]
    ring
  rw [hi]
  have hcase : n/l = i ∨ n/l = i+1 := by unfold i; omega
  rcases hcase with h|h
  · rw [down,h,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (Nat.cast_nonneg _) (blocks_nn _ _ _ _)
  · have he : down n l = tileEnd l i := by unfold down tileEnd;rw [h]
    rw [he]
    exact tileBound c d hl (he ▸ (show down n l ≤ n from Nat.div_mul_le_self _ _)) hn

def allBlocks (c : ℕ → ℂ) (U d : ℕ) : ℝ :=
  ∑ k ∈ range (depths U), blocks c (2^k) U d

lemma allBlocks_nn (c : ℕ → ℂ) (U d : ℕ) : 0 ≤ allBlocks c U d :=
  sum_nonneg (fun _ _ => blocks_nn _ _ _ _)

theorem partialBound (c : ℕ → ℂ) (d : ℕ) (hn : n ≤ U) :
    ‖signedSum c d n‖^2 ≤ n * (depths U:ℝ) * allBlocks c U d := by
  let F := fun k => signedSum c d (down n (2^k))
  have h₀ : F 0 = signedSum c d n := by simp only [F,down,pow_zero,Nat.div_one,mul_one]
  have hEnd : F (depths U) = 0 := by
    have ht : n < 2^(depths U) := hn.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) U)
    simp [F,down,Nat.div_eq_of_lt ht,signedSum]
  have he : signedSum c d n = ∑ k ∈ range (depths U), (F k - F (k+1)) := by
    rw [sum_range_sub',h₀,hEnd,sub_zero]
  have hbound : ∑ k ∈ range (depths U), ‖F k - F (k+1)‖^2 ≤ n * allBlocks c U d := by
    rw [allBlocks,mul_sum]
    refine sum_le_sum fun k _ => ?_
    unfold F
    rw [pow_succ]
    exact stepBound c d (by positivity) hn
  have hcs := sum_mul_sq_le_sq_mul_sq (range (depths U))
    (fun _ => (1:ℝ)) (fun k => ‖F k - F (k+1)‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hcs
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hcs.trans ((mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)).trans_eq (by ring)))

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveMaximalV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open ArithmeticFunction
open scoped LSeries.notation
variable {m n j l : ℕ} {c : ℕ → ℂ}

theorem maximal_mean {C : ℝ} {D : Finset ℕ} (hc : Major c)
    (hC : 0 ≤ C) (h : RowMean U D C) :
    ∑ d ∈ D, allBlocks c U d ≤ D.card * (13*C * (depths U * (Real.log U)^2)) := by
  unfold allBlocks
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range (depths U), D.card * (C * (13 * (Real.log U)^2)) :=
      sum_le_sum (fun _ _ => blocks_mean hc (by positivity) hC h)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

theorem depths_le (hu : 1 ≤ U) :
    (depths U:ℝ) ≤ (1 + 1/Real.log 2) * (1+Real.log U) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hx := Real.log_nonneg (show (1:ℝ) ≤ U by exact_mod_cast hu)
  have h₁ : (2:ℝ)^(Nat.log 2 U) ≤ U := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : U ≠ 0)
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow] at h₂
  have h₃ := (le_div_iff₀ hl).mpr h₂
  rw [depths,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ Real.log U/Real.log 2 + 1 := by linarith
    _ ≤ _ := by
      rw [show (1+1/Real.log 2)*(1+Real.log U) =
        Real.log U/Real.log 2 + 1 + 1/Real.log 2 + Real.log U by ring]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) hx

def sharpCost (b : ℝ) := Real.sqrt b * (1 + 1/Real.log 2)

theorem sharpCost_nn (b : ℝ) : 0 ≤ sharpCost b := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold sharpCost; positivity

def Partial (c : ℕ → ℂ) (U d : ℕ) (A : ℝ) : Prop :=
  ∀ n ≤ U, ‖signedSum c d n‖ ≤ A * (1 + Real.log U)^2 * Real.sqrt n

lemma partial_of_energy (hu : 1 ≤ U) (hb : 0 ≤ b)
    (he : allBlocks c U d ≤ b * (depths U * (Real.log U)^2)) :
    Partial c U d (sharpCost b) := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ U by exact_mod_cast hu)
  intro n hn
  have hs : ‖signedSum c d n‖ ≤
      Real.sqrt b * (depths U:ℝ) * Real.log U * Real.sqrt n := by
    refine le_of_sq_le_sq ((partialBound c d hn).trans ?_) (by positivity)
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ) * (depths U:ℝ))).trans_eq
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hb,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hlog : Real.log U ≤ 1 + Real.log U := by linarith
  exact hs.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (depths_le hu) (Real.sqrt_nonneg b))
      hlog hl (by have := Real.log_pos (by norm_num : (1:ℝ) < 2);positivity))
    (Real.sqrt_nonneg n)).trans_eq (by unfold sharpCost;ring))

theorem partial_control (he : 0 < ε) (hc : Major c) :
    MeanControl ε (fun U d b => Partial c U d (sharpCost b)) := by
  obtain ⟨C,_,hC,_,hD⟩ := full_mean he
  refine ⟨13*C,by positivity,?_⟩
  filter_upwards [hD,eventually_gt_atTop 1] with U hU hu
  have hl := Real.log_pos (show (1:ℝ) < U by exact_mod_cast hu)
  have hd : 0 < depths U := Nat.succ_pos _
  have ht : 0 < depths U * (Real.log U)^2 := by positivity
  refine ⟨fun d => allBlocks c U d / (depths U * (Real.log U)^2),?_,?_⟩
  · rw [←sum_div,div_le_iff₀ ht]
    exact (maximal_mean hc hC.le hU.2.2).trans_eq (by ring)
  · intro d _
    have hn := div_nonneg (allBlocks_nn c U d) ht.le
    exact ⟨hn,fun _ hb => partial_of_energy hu.le (hn.trans hb) ((div_le_iff₀ ht).mp hb)⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveBandsV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open ArithmeticFunction
open scoped LSeries.notation
variable {m n j l : ℕ} {c : ℕ → ℂ}
variable {V k : ℕ} {D : Finset ℕ} {C : ℝ}

lemma RowMean.down (h : RowMean U D C) (hv : V ≤ U) : RowMean V D C := by
  intro I P a hp
  refine h I P a ?_
  intro n hn
  obtain ⟨hn₀,hc,hr⟩ := hp n hn
  exact ⟨hn₀,hc.trans hv,hr.trans hv⟩

def bandEnd (U k : ℕ) := min U (2^(2^(k+1)))

def bandPrice (k : ℕ) : ℝ := ((k:ℝ)+2)^2

lemma bandPrice_pos (k : ℕ) : 0 < bandPrice k := by unfold bandPrice;positivity

lemma band_covers (hn : n ≤ U) :
    n ≤ bandEnd U (bandNo n) ∧ bandNo n ∈ range (U+2) := by
  have h₀ : n < 2^depths n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h₁ : depths n < 2^(bandNo n + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (depths n)
  have h₂ := Nat.log_le_self 2 (depths n)
  have h₃ := Nat.log_le_self 2 n
  refine ⟨le_min hn (h₀.le.trans (Nat.pow_le_pow_right (by decide) h₁.le)),?_⟩
  rw [mem_range,bandNo];unfold depths at *; omega

lemma band_low (hu : 2 ≤ U) (k : ℕ) : 2 ≤ bandEnd U k :=
  le_min hu (show 2^1 ≤ 2^(2^(k+1)) from Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr (by positivity)))

lemma band_log (hu : 2 ≤ U) (hn : 1 ≤ n) :
    1 + Real.log (bandEnd U (bandNo n)) ≤ 3 * (1 + Real.log n) := by
  have h₀ := band_low hu (bandNo n)
  have h₁ : (bandEnd U (bandNo n):ℝ) ≤ (2:ℝ)^(2^(bandNo n + 1) : ℕ) := by
    exact_mod_cast min_le_right U (2^(2^(bandNo n+1)))
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow,pow_succ,Nat.cast_mul,Nat.cast_ofNat] at h₂
  have h₃ : ((2^bandNo n:ℕ):ℝ) ≤ Nat.log 2 n + (1:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show depths n ≠ 0 by unfold depths;omega)
  have h₄ : (2:ℝ)^Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h₅ := Real.log_le_log (by positivity) h₄
  rw [Real.log_pow] at h₅
  have h₆ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₇ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith [mul_le_mul_of_nonneg_right h₃ h₆.le,Real.log_natCast_nonneg n]

theorem band_budget (N : ℕ) :
    ∑ k ∈ range N, 1/bandPrice k ≤ 1 := by
  let f := fun k : ℕ => 1/((k:ℝ)+1)
  have h₁ (k : ℕ) : 1/bandPrice k ≤ f k - f (k+1) := by
    simp only [bandPrice,f,Nat.cast_add,Nat.cast_one]
    rw [show (k:ℝ)+1+1=k+2 by ring]
    field_simp
    linarith
  apply (sum_le_sum (s:=range N) (fun k _ => h₁ k)).trans
  rw [sum_range_sub']
  have h₀ : f 0 = 1 := by norm_num [f]
  rw [h₀]
  exact sub_le_self _ (by unfold f; positivity)

theorem across {F : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (hw : ∀ V, 2 ≤ V → 0 < w V)
    (hf : ∀ V d, 0 ≤ F V d) (he : 0 < ε)
    (hm : ∀ {D : Finset ℕ} {V : ℕ} {C : ℝ}, 0 ≤ C → RowMean V D C →
      ∑ d ∈ D, F V d ≤ D.card * (13*C * w V)) :
    MeanControl ε (fun U d b => ∀ k ∈ range (U+2),
      F (bandEnd U k) d ≤ b * bandPrice k * w (bandEnd U k)) := by
  obtain ⟨C,_,hC,_,hD⟩ := full_mean he
  refine ⟨13*C,by positivity,?_⟩
  filter_upwards [hD,eventually_ge_atTop 2] with U hU hu
  let D := fullWindow ε U
  let fee := fun k d => F (bandEnd U k) d / (bandPrice k * w (bandEnd U k))
  have hpos (k : ℕ) := mul_pos (bandPrice_pos k) (hw _ (band_low hu k))
  have hn (k d : ℕ) : 0 ≤ fee k d := div_nonneg (hf _ _) (hpos k).le
  have hmean (k : ℕ) : ∑ d ∈ D, fee k d ≤ D.card * (13*C) * (1/bandPrice k) := by
    unfold fee
    rw [←sum_div,div_le_iff₀ (hpos k)]
    apply (hm hC.le (hU.2.2.down (min_le_left U (2^(2^(k+1)))))).trans_eq
    have hp := bandPrice_pos k
    unfold D bandEnd
    field_simp
  refine ⟨fun d => ∑ k ∈ range (U+2), fee k d,?_,?_⟩
  · rw [sum_comm]
    apply (sum_le_sum (fun k _ => hmean k)).trans
    rw [←mul_sum]
    exact mul_le_of_le_one_right (by positivity) (band_budget _)
  · intro d _
    refine ⟨sum_nonneg (fun k _ => hn k d),?_⟩
    intro b hb k hk
    have h : fee k d ≤ b := (single_le_sum (f:=fun k => fee k d) (fun k _ => hn k d) hk).trans hb
    rw [mul_assoc]
    exact (div_le_iff₀ (hpos k)).mp h

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveLocalV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open ArithmeticFunction
open scoped LSeries.notation
variable {m n j l : ℕ} {c : ℕ → ℂ}

def Hard (c : ℕ → ℂ) (U d : ℕ) (b : ℝ) : Prop :=
  ∀ n ≤ U, ‖signedSum c d n‖ ≤
    sharpCost b * min ((1 + Real.log U)^2) (9 * localLog n) * Real.sqrt n

lemma sharp_scale (hb : 0 ≤ b) (k : ℕ) :
    sharpCost (b * bandPrice k) = sharpCost b * (k+2) := by
  unfold sharpCost bandPrice
  rw [Real.sqrt_mul hb,Real.sqrt_sq (by positivity)]
  ring

lemma hard_control (he : 0 < ε) (hc : Major c) : MeanControl ε (Hard c) := by
  let w := fun V : ℕ => depths V * (Real.log V)^2
  have hw (V : ℕ) (hv : 2 ≤ V) : 0 < w V := by
    have h : (1:ℝ) < V := by exact_mod_cast (show 1 < V by omega)
    have hl := Real.log_pos h
    have hd : 0 < depths V := Nat.succ_pos _
    unfold w;positivity
  have haux := across hw (allBlocks_nn c) he (fun hC h => maximal_mean hc hC h)
  apply ((partial_control he hc).pair haux).mono
  filter_upwards [eventually_ge_atTop 2] with U hu
  rintro d _ b hb ⟨hp,hl⟩ n hn
  have hx := sharpCost_nn b
  rcases min_choice ((1+Real.log U)^2) (9 * localLog n) with ht|ht
  · rw [ht];exact hp n hn
  rw [ht]
  by_cases hn₀ : n = 0
  · simp [hn₀,signedSum]
  have h₀ : 1 ≤ n := by omega
  let k := bandNo n
  have hv := band_low hu k
  obtain ⟨hnv,hk⟩ := band_covers hn
  have ha := partial_of_energy (by omega : 1 ≤ bandEnd U k)
    (mul_nonneg hb (bandPrice_pos k).le) (hl k hk) n hnv
  rw [sharp_scale hb] at ha
  have hh := pow_le_pow_left₀ (by have := Real.log_natCast_nonneg (bandEnd U k);positivity)
    (band_log hu h₀) 2
  apply ha.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ sharpCost b * ((k:ℝ)+2))).trans_eq
  unfold localLog k;ring

def chiLambda (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := χ n * (Λ n:ℝ)

def classLambda (a : ZMod q) (n : ℕ) : ℂ := (vonMangoldt.residueClass a n:ℝ)

lemma chiLambda_major (χ : DirichletCharacter ℂ q) : Major (chiLambda χ) := by
  intro n
  rw [chiLambda,norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)

lemma classLambda_major (a : ZMod q) : Major (classLambda a) := by
  intro n
  rw [classLambda,Complex.norm_real,
    Real.norm_of_nonneg (vonMangoldt.residueClass_nonneg _ _)]
  exact vonMangoldt.residueClass_le _ _

def HardLevel (q U d : ℕ) (b : ℝ) : Prop :=
  (∀ χ : DirichletCharacter ℂ q, Hard (chiLambda χ) U d b) ∧
  (∀ a : ZMod q, Hard (classLambda a) U d b)

theorem hard_levels (Q : ℕ) (he : 0 < ε) :
    MeanControl ε (fun U d b => ∀ (q : ℕ) [NeZero q], q ≤ Q → HardLevel q U d b) := by
  let P := fun (i : Fin Q) (U d : ℕ) (b : ℝ) => HardLevel (i.val+1) U d b
  have h : ∀ i, MeanControl ε (P i) := by
    intro i
    exact (MeanControl.finite (P:=fun χ : DirichletCharacter ℂ (i.val+1) => Hard (chiLambda χ))
      (fun χ => hard_control he (chiLambda_major χ))).pair
      (MeanControl.finite (P:=fun a : ZMod (i.val+1) => Hard (classLambda a))
        (fun a => hard_control he (classLambda_major a)))
  apply (MeanControl.finite h).mono
  apply Eventually.of_forall
  intro V d _ b _ ht q hq hq'
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ i => exact ht ⟨i,by omega⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveRawV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open ArithmeticFunction
open scoped LSeries.notation
variable {m n j l : ℕ} {c : ℕ → ℂ}

def primeRow (a : ZMod q) (n : ℕ) := if n.Prime then classLambda a n else 0

lemma primeRow_major (a : ZMod q) : Major (primeRow a) := by
  intro n
  rw [primeRow]
  split
  · exact classLambda_major a n
  · rw [norm_zero];exact vonMangoldt_nonneg

lemma raw_of_hard [Fact d.Prime] (h : HardLevel q U d b)
    (hp : ∀ a : ZMod q, Hard (primeRow a) U d b) :
    Raw q U d (sharpCost b) := by
  constructor
  · intro χ n hn
    simpa only [signedSum,chiLambda,symbol_at,Complex.ofReal_intCast,hardScale,mul_assoc]
      using h.1 χ n hn
  · intro a n hn
    simpa only [signedSum,classLambda,symbol_at,←Complex.ofReal_mul,←Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs,hardScale,mul_assoc] using h.2 a n hn
  · intro a n hn
    have hrow : signedSum (primeRow a) d n =
        ((∑ p ∈ (Ioc 0 n).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a),
          Real.log p * (legendreSym d p : ℝ)):ℝ) := by
      rw [signedSum,sum_filter,Complex.ofReal_sum]
      refine sum_congr rfl fun p _ => ?_
      by_cases ht : p.Prime
      · simp [primeRow,ht,classLambda,symbol_at,vonMangoldt.residueClass,
          Set.indicator, vonMangoldt_apply_prime ht]
        split <;> simp
      · simp [primeRow,ht]
    have ht := hp a n hn
    rw [hrow,Complex.norm_real,Real.norm_eq_abs] at ht
    rw [hardScale,←mul_assoc]
    exact ht

theorem raw_levels (Q : ℕ) (he : 0 < ε) :
    MeanControl ε (fun U d b => ∀ [Fact d.Prime], ∀ (q : ℕ) [NeZero q],
      q ≤ Q → Raw q U d (sharpCost b)) := by
  let P := fun (i : Fin Q) (U d : ℕ) (b : ℝ) =>
    ∀ a : ZMod (i.val+1), Hard (primeRow a) U d b
  have h : ∀ i, MeanControl ε (P i) := by
    intro i
    exact MeanControl.finite (P:=fun a : ZMod (i.val+1) => Hard (primeRow a))
        (fun a => hard_control he (primeRow_major a))
  apply ((hard_levels Q he).pair (MeanControl.finite h)).mono
  apply Eventually.of_forall
  rintro V d _ b _ ⟨hl,ht⟩ hd q hq hq'
  apply raw_of_hard (hl q hq')
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ i => exact ht ⟨i,by omega⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveSignsV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
open ArithmeticFunction
open scoped LSeries.notation
variable {m n j l : ℕ} {c : ℕ → ℂ}
open AegisOmega.ClassSupply
variable {a : ZMod q} {e : ℤ} {X Y N : ℕ} {A : ℝ}

def massP (S : Finset ℕ) := ∑ p ∈ S, Real.log p

lemma mass_mono {S T : Finset ℕ} (h : S ⊆ T) : massP S ≤ massP T :=
  sum_le_sum_of_subset_of_nonneg h (fun n _ _ => Real.log_natCast_nonneg n)

lemma progress_mono (a : ZMod q) (hy : Y ≤ m) (hx : n ≤ X) :
    progress a m n ⊆ progress a Y X := by
  intro p hp
  obtain ⟨h,h'⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy.trans_lt h₁,h₂.trans hx⟩,h'⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveSharpV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d Q q : ℕ} {ε δ β α γ b B : ℝ} {K : Set ℂ}
variable {S D : Finset ℕ} {C σ H : ℝ}

lemma RowMean.restrict (h : RowMean U D C) (hs : S ⊆ D)
    (hδ : δ < 1) (hC : 0 ≤ C) (hc : (1-δ)*D.card ≤ (S.card:ℝ)) :
    RowMean U S (C/(1-δ)) := by
  have h₀ := sub_pos.mpr hδ
  intro I P a hp
  apply (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun d => rows I P a d) (fun d _ _ => by unfold rows;exact sum_nonneg fun _ _ => sq_nonneg _)).trans
  apply (h I P a hp).trans
  have ht : 0 ≤ packetMass I P a := nonneg _ _ _
  apply le_trans _ (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ C/(1-δ)*packetMass I P a by positivity))
  apply le_of_eq
  field_simp

theorem quadratic_sharp (he : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C L W : ℝ, 0 < C ∧ 0 < L ∧ 0 < W ∧
    ∀ (Q : ℕ) (σ H β γ : ℝ), 1/2 < β → 0 < γ → γ < σ-1/2 →
      ∃ A B V Z : ℝ, 0 < A ∧ 0 < B ∧ 0 ≤ V ∧ 0 ≤ Z ∧
      ∀ᶠ U : ℕ in atTop, ∀ (ι : Type*) (I : Finset ι)
        (T : Finset ℕ) (a : ι → ℕ → ℂ), packetSupport T U →
        ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ fullWindow ε U ∧
          (1-δ) * (fullWindow ε U).card ≤ (S.card:ℝ) ∧
          (U:ℝ)^(2+ε) ≤ S.card * (L * Real.log U) ∧ RowMean U S W ∧
          ∀ d ∈ S, multiLevel Q ε σ H U d ∧ rows I T a d ≤ C * packetMass I T a ∧
            ∀ [Fact d.Prime], ∀ (q : ℕ) [NeZero q], q ≤ Q →
              AtLevel q (box σ H) β γ U d B V ∧ Endpoint q U d A ∧ Raw q U d Z := by
  obtain ⟨C,_,hC,_,hK⟩ := quadratic_arithmetic he (half_pos hδ) (by linarith)
  obtain ⟨W,L,hW,hL,hF⟩ := full_mean he
  have hp := sub_pos.mpr hδ'
  refine ⟨C,L/(1-δ),W/(1-δ),hC,by positivity,by positivity,?_⟩
  intro Q σ H β γ hb hg hh
  obtain ⟨A,B,V,hA,hB,hV,hA'⟩ := hK Q σ H β γ hb hg hh
  obtain ⟨b,_,hR⟩ := (raw_levels Q he).good (half_pos hδ)
  refine ⟨A,B,V,sharpCost b,hA,hB,hV,sharpCost_nn b,?_⟩
  filter_upwards [hA',hR,hF,eventually_ge_atTop 1] with U hU hw hD hu
  intro ι I T a ht
  obtain ⟨S,_,hS,hs,_,h⟩ := hU ι I T a ht
  obtain ⟨Y,hY,hy,h'⟩ := hw
  have hc := dense_inter hS hY hs hy
  have hd : 0 < ((fullWindow ε U).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hD.1)
  have ht' : (S ∩ Y).Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hp hd).trans_le hc))
  have hsub : S ∩ Y ⊆ fullWindow ε U := Subset.trans inter_subset_left hS
  refine ⟨S ∩ Y,ht',hsub,hc,transfer_supply hu hδ' hL hD.2.1 hc,
    hD.2.2.restrict hsub hδ' hW.le hc,?_⟩
  intro d hm
  obtain ⟨hd₁,hd₂⟩ := mem_inter.mp hm
  obtain ⟨hr,hp',ha⟩ := h d hd₁
  refine ⟨hr,hp',?_⟩
  intro hf q hq hqq
  exact ⟨(ha q hqq).1,(ha q hqq).2,h' d hd₂ q hqq⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveCutV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d p : ℕ} {P D : Finset ℕ} {C r ε : ℝ}

def signSum (P : Finset ℕ) (u : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ P, u p * symbol d p

theorem RowMean.signs (h : RowMean U D C) (hp : support P U) (u : ℕ → ℝ) :
    ∑ d ∈ D, (signSum P u d)^2 ≤ D.card * (C * ∑ p ∈ P, (u p)^2) := by
  let a : Unit → ℕ → ℂ := fun _ p => u p
  have ht := h {()} P a
    (interval_packets fun p h => ⟨(hp p h).1.pos,(hp p h).2.2⟩)
  rw [packetMass,packet_trace _ _ _ (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)] at ht
  simpa only [rows,trace,a,sum_singleton,←Complex.ofReal_mul,←Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,signSum] using ht

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveMixV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {U d p : ℕ} {P D : Finset ℕ} {C r ε : ℝ}
open Function
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {i j : ι}
variable {S : ι → Finset ℕ} {E : Finset (ι × ι)}

lemma symbol_global (d p : ℕ) : |symbol d p| ≤ 1 := by
  by_cases hp : d.Prime
  · let _ : Fact d.Prime := ⟨hp⟩
    exact symbol_bound _ _
  · simp [symbol,hp]

end AegisOmega.KernelMean.Packet.Dyadic
end
end
