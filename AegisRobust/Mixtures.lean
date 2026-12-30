/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Extremal

/-! Erasure, separation, compression and capped mixtures. -/

@[expose] public section

/- AegisSieveFormUniversalV1 -/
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

theorem nearly_half.{u} (he : 0 < ε) (hm : 0 < m) (hl : SeparatesLevels l)
    (hc : 0 < c) (hc' : c < 1/2) :
    ∃ t : ℝ, 0 < t ∧ OnOneCell.{u} ε l fun _ r U S =>
      RowWins ε c l r U S (fun w => t*rowSize w) := by
  let M := ∏ i, l i
  let _ : NeZero M := ⟨prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (l i))⟩
  obtain ⟨A,hA,hh⟩ := row_tax hm hl
  have hp := Nat.totient_pos.mpr (NeZero.pos M)
  have h₁ : 0 < 1-2*c := by linarith
  have h₂ : 0 < 4*A*Real.sqrt M.totient := by positivity
  obtain ⟨t,ht,ht'⟩ := exists_between (div_pos h₁ h₂)
  refine ⟨t,ht,every_row_at he hm (M:=M) (fun i => dvd_prod_of_mem l (mem_univ i))
    hh hA hc ht ?_⟩
  unfold arm
  linarith only [(lt_div_iff₀ h₂).mp ht']

lemma bagua_phi : (18480:ℕ).totient = 3840 := by
  rw [show (18480:ℕ) = 2^4*3*5*7*11 by rfl,
    Nat.totient_mul (by decide : Nat.Coprime (2^4*3*5*7) 11),
    Nat.totient_mul (by decide : Nat.Coprime (2^4*3*5) 7),
    Nat.totient_mul (by decide : Nat.Coprime (2^4*3) 5),
    Nat.totient_mul (by decide : Nat.Coprime (2^4) 3),
    Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 4),
    Nat.totient_prime (by decide : Nat.Prime 3),
    Nat.totient_prime (by decide : Nat.Prime 5),
    Nat.totient_prime (by decide : Nat.Prime 7),
    Nat.totient_prime (by decide : Nat.Prime 11)]
  rfl

theorem h64_rows.{u} (he : 0 < ε) (hc : 0 < c) (ht : 0 < t)
    (h : 2*c + 2268*t*Real.sqrt 3840 < 1) :
    OnOneCell.{u} ε baguaLevel fun _ r U S =>
      RowWins ε c baguaLevel r U S (fun w => t*rowSize w) := by
  apply every_row_at he (by decide) (M:=18480) (fun i => (level_key i).2.1)
    ((bagua_optimal 567).mpr le_rfl) (by norm_num) hc ht
  rw [arm,bagua_phi]
  push_cast
  linarith only [h]

theorem h64_fortynine.{u} (he : 0 < ε) :
    OnOneCell.{u} ε baguaLevel fun _ r U S =>
      RowWins ε (49/100) baguaLevel r U S (fun w => (1/7100000)*rowSize w) := by
  apply h64_rows he (by norm_num) (by norm_num)
  linarith only [show Real.sqrt 3840 ≤ 62 from Real.sqrt_le_iff.mpr (by norm_num)]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormOutliersV1 -/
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

lemma survives {D F E : Finset ℕ} (hF : (F.card:ℝ) ≤ c*D.card)
    (hE : c*D.card < (E.card:ℝ)) : ∃ d ∈ E, d ∉ F := by
  by_contra! ha
  exact (not_le_of_gt (hF.trans_lt hE)) (Nat.cast_le.mpr (card_le_card ha))

def evaluateRow (w y : Fin m → ℝ) := ∑ i, w i * y i

lemma withstand (w x y z : Fin m → ℝ) (h : ∀ i, |x i - z i| ≤ v)
    (hy : ∀ i, |y i|+v ≤ B) (hz : B * rowSize w ≤ evaluateRow w z) :
    evaluateRow w y ≤ evaluateRow w x := by
  have hh : evaluateRow w y - evaluateRow w x + evaluateRow w z ≤ B * rowSize w := by
    simp only [evaluateRow,rowSize,←sum_sub_distrib,←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    have ht : |y i - (x i - z i)| ≤ B :=
      (abs_sub _ _).trans ((add_le_add le_rfl (h i)).trans (hy i))
    rw [show w i*y i - w i*x i + w i*z i = (y i - (x i - z i))*w i by ring]
    exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  linarith only [hh,hz]

theorem RowWins.after_loss (h : RowWins ε c l r U S (fun w => t*rowSize w))
    (hm : 0 < m) (hs : S ⊆ fullWindow ε U)
    {F : Finset ℕ} (hF : (F.card:ℝ) ≤ c*(fullWindow ε U).card)
    {x : ℕ → Fin m → ℝ} (hx : FitsReadings l (S \ F) r x v)
    {y : Fin m → ℝ} (hy : ∀ i, |y i|+v ≤ t * meshScale 1 (r^4)) (w : Fin m → ℝ) :
    ∃ d ∈ S \ F, evaluateRow w y ≤ evaluateRow w (x d) := by
  by_cases hw : w = 0
  · have hn : (fun _ : Fin m => (1:ℝ)) ≠ 0 := by
      intro he
      exact one_ne_zero (congrFun he ⟨0,hm⟩)
    obtain ⟨E,hE,hc,_⟩ := h _ hn
    obtain ⟨d,hd,hout⟩ := survives hF hc
    exact ⟨d,mem_sdiff.mpr ⟨hE hd,hout⟩,by simp [evaluateRow,hw]⟩
  obtain ⟨E,hE,hc,hp⟩ := h w hw
  obtain ⟨d,hd,hout⟩ := survives hF hc
  let _ : Fact d.Prime := ⟨(in_full.mp (hs (hE hd))).2.2.1⟩
  have hd' : d ∈ S \ F := mem_sdiff.mpr ⟨hE hd,hout⟩
  choose p hfit using hx d hd'
  refine ⟨d,hd',withstand w _ _ (fun i => cellValue d (l i) r (p i)) hfit hy ?_⟩
  rw [mul_right_comm]
  exact hp d hd p

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormHullV1 -/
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

lemma row_functional (g : (Fin m → ℝ) →L[ℝ] ℝ) (x : Fin m → ℝ) :
    evaluateRow (fun i => g (Pi.single i 1)) x = g x := by
  have he : (∑ i, x i • (Pi.single i (1:ℝ) : Fin m → ℝ)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = g (∑ i, x i • (Pi.single i (1:ℝ) : Fin m → ℝ)) := by
      simp only [evaluateRow,map_sum,map_smul,smul_eq_mul]
      exact sum_congr rfl fun i _ => mul_comm _ _
    _ = _ := congrArg g he

theorem contains_point {x : ℕ → Fin m → ℝ} {y : Fin m → ℝ}
    (h : ∀ w, ∃ d ∈ S, evaluateRow w y ≤ evaluateRow w (x d)) :
    y ∈ convexHull ℝ (x '' (↑S : Set ℕ)) := by
  by_contra hn
  obtain ⟨g,z,hg,hz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((S.finite_toSet.image x).isClosed_convexHull ℝ) hn
  obtain ⟨d,hd,hh⟩ := h (fun i => g (Pi.single i 1))
  rw [row_functional,row_functional] at hh
  exact (not_le_of_gt ((hg (x d) (subset_convexHull ℝ _ ⟨d,hd,rfl⟩)).trans hz)) hh

theorem compress_point {x : ℕ → Fin m → ℝ} {y : Fin m → ℝ}
    (h : y ∈ convexHull ℝ (x '' (↑S : Set ℕ))) : PositiveMix S x y := by
  obtain ⟨ι,inst,z,w,hz,hi,hw,h1,h2⟩ := eq_pos_convex_span_of_mem_convexHull h
  choose d hd he using fun i => hz (Set.mem_range_self i)
  have hinj : Function.Injective d := by
    intro i j hij
    apply hi.injective
    rw [←he i,←he j,hij]
  have heq : ∀ i, x (d i) = z i := he
  let e := (Fintype.equivFin ι).symm
  have hne : 0 < Fintype.card ι := by
    by_contra! h0
    let _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
    simp at h1
  have hcard := hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
  refine ⟨_,d ∘ e,w ∘ e,hne,?_,hinj.comp e.injective,fun i => hd _,fun i => hw _,
    (Equiv.sum_comp e w).trans h1,?_⟩
  · simpa only [Module.finrank_pi,Fintype.card_fin] using hcard
  · simp only [Function.comp_apply,heq]
    exact (Equiv.sum_comp e (fun i => w i • z i)).trans h2

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormBalanceV1 -/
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

theorem RowWins.resilient (hm : 0 < m) (hs : S ⊆ fullWindow ε U)
    (hw : RowWins ε c l r U S (fun w => t*rowSize w)) :
    Resilient ε c t l r U S := by
  intro F hF x e _ hx y hy
  exact compress_point (contains_point (hw.after_loss hm hs hF hx hy))

theorem many_centres.{u} (he : 0 < ε) (hm : 0 < m) (hl : SeparatesLevels l)
    (hc : 0 < c) (hc' : c < 1/2) :
    ∃ t : ℝ, 0 < t ∧ OnOneCell.{u} ε l fun _ r U S =>
      RowWins ε c l r U S (fun w => t*rowSize w) ∧ Resilient ε c t l r U S := by
  obtain ⟨t,ht,hr⟩ := nearly_half.{u} he hm hl hc hc'
  exact ⟨t,ht,hr.post (fun _ _ _ _ _ _ _ hs h => ⟨h,h.resilient hm hs⟩)⟩

theorem h64_resilient.{u} (he : 0 < ε) :
    OnOneCell.{u} ε baguaLevel fun _ r U S =>
      RowWins ε (49/100) baguaLevel r U S (fun w => (1/7100000)*rowSize w) ∧
      Resilient ε (49/100) (1/7100000) baguaLevel r U S :=
  (h64_fortynine.{u} he).post (fun _ _ _ _ _ _ _ hs h => ⟨h,h.resilient (by decide) hs⟩)

theorem actual_fit (l : Fin m → ℕ) [∀ i, NeZero (l i)] (r : ℕ)
    (p : ℕ → Fin m → CellPick r) (S : Finset ℕ) : FitsReadings l S r (actualRead l r p) 0 := by
  intro d _ hd i
  refine ⟨p d i,?_⟩
  simp [actualRead,hd.out]

theorem h64_balance.{u} (he : 0 < ε) :
    OnOneCell.{u} ε baguaLevel fun _ r U S =>
      ∀ F : Finset ℕ, (F.card:ℝ) ≤ (49/100)*(fullWindow ε U).card →
      ∀ p : ℕ → Fin 64 → CellPick r,
        PositiveMix (S \ F) (actualRead baguaLevel r p) 0 := by
  apply (h64_resilient.{u} he).post
  intro _ _ _ r U S hr _ h F hF p
  refine h.2 F hF _ 0 le_rfl (actual_fit _ _ p _) _ fun i => ?_
  simp only [Pi.zero_apply,abs_zero,add_zero]
  exact mul_nonneg (by norm_num) (read64_positive hr).le

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormBulkV1 -/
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

theorem RowWins.retain (h : RowWins ε c l r U S (fun w => t*rowSize w))
    (hm : 0 < m) (hs : S ⊆ fullWindow ε U)
    {F : Finset ℕ} (hk : (F.card:ℝ) + k ≤ c*(fullWindow ε U).card)
    {x : ℕ → Fin m → ℝ} (hx : FitsReadings l (S \ F) r x v)
    {y : Fin m → ℝ} (hy : ∀ i, |y i|+v ≤ t * meshScale 1 (r^4)) (w : Fin m → ℝ) :
    ∃ T ∈ (S \ F).powersetCard (k+1), ∀ d ∈ T, evaluateRow w y ≤ evaluateRow w (x d) := by
  let E := (S \ F).filter fun d => evaluateRow w y ≤ evaluateRow w (x d)
  suffices hh : k+1 ≤ E.card by
    obtain ⟨T,hT,he⟩ := exists_subset_card_eq hh
    exact ⟨T,mem_powersetCard.mpr ⟨hT.trans (filter_subset _ _),he⟩,
      fun d hd => (mem_filter.mp (hT hd)).2⟩
  by_contra! hh
  have hcard : ((F ∪ E).card:ℝ) ≤ c*(fullWindow ε U).card := by
    apply le_trans _ hk
    have hu : (F ∪ E).card ≤ F.card + k := by have := card_union_le F E; omega
    exact_mod_cast hu
  have hsub : S \ (F ∪ E) ⊆ S \ F := fun d hd =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hd).1,fun h' => (mem_sdiff.mp hd).2 (mem_union_left _ h')⟩
  obtain ⟨d,hd,hge⟩ := h.after_loss hm hs hcard (fun d hd' => hx d (hsub hd')) hy w
  exact (mem_sdiff.mp hd).2 (mem_union_right _ (mem_filter.mpr ⟨hsub hd,hge⟩))

def bulkAverage (x : ℕ → Fin m → ℝ) (T : Finset ℕ) :=
  (T.card:ℝ)⁻¹ • ∑ d ∈ T, x d

lemma average_ge {x : ℕ → Fin m → ℝ} {y : Fin m → ℝ} (hS : 0 < S.card)
    (hw : ∀ d ∈ S, evaluateRow w y ≤ evaluateRow w (x d)) :
    evaluateRow w y ≤ evaluateRow w (bulkAverage x S) := by
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast hS
  have hh := sum_le_sum hw
  rw [sum_const,nsmul_eq_mul] at hh
  suffices ha : evaluateRow w (bulkAverage x S) = (S.card:ℝ)⁻¹ * ∑ d ∈ S, evaluateRow w (x d) by
    rw [ha,le_inv_mul_iff₀ hp]
    exact hh
  simp only [bulkAverage,evaluateRow,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormCapacityV1 -/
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

theorem capped_convex (S : Finset ℕ) (k : ℕ) (x : ℕ → Fin m → ℝ) :
    Convex ℝ {y | CappedMix S k x y} := by
  rintro y ⟨p,hp,hp',h1,h2⟩ z ⟨q,hq,hq',h3,h4⟩ a b ha hb hab
  refine ⟨fun d => a*p d+b*q d,fun d => ⟨?_,?_⟩,?_,?_,?_⟩
  · exact add_nonneg (mul_nonneg ha (hp d).1) (mul_nonneg hb (hq d).1)
  · exact (add_le_add (mul_le_mul_of_nonneg_left (hp d).2 ha)
      (mul_le_mul_of_nonneg_left (hq d).2 hb)).trans (by rw [←add_mul,hab,one_mul])
  · intro d hd
    simp [hp' d hd,hq' d hd]
  · rw [sum_add_distrib,←mul_sum,←mul_sum,h1,h3,mul_one,mul_one,hab]
  · simp only [add_smul,mul_smul,sum_add_distrib,←Finset.smul_sum,h2,h4]

theorem capped_average {T : Finset ℕ} (hk : 0 < k) (hT : T ∈ S.powersetCard k)
    (x : ℕ → Fin m → ℝ) : CappedMix S k x (bulkAverage x T) := by
  obtain ⟨ht,he⟩ := mem_powersetCard.mp hT
  have hf : S.filter (· ∈ T) = T := filter_mem_eq_inter |>.trans (inter_eq_right.mpr ht)
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨fun d => if d ∈ T then (k:ℝ)⁻¹ else 0,fun d => ?_,?_,?_,?_⟩
  · dsimp only
    split <;> constructor <;> first | exact le_rfl | positivity
  · intro d hd
    exact ite_eq_right (mt (@ht d) hd)
  · rw [←sum_filter,hf,sum_const,nsmul_eq_mul,he,mul_inv_cancel₀ hp.ne']
  · simp only [ite_smul,zero_smul,←sum_filter,hf,bulkAverage,he,Finset.smul_sum]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormDiffuseV1 -/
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

lemma capped_separate {x : ℕ → Fin m → ℝ} {y : Fin m → ℝ} (hk : 0 < k)
    (h : ∀ w, ∃ T ∈ S.powersetCard k, evaluateRow w y ≤ evaluateRow w (bulkAverage x T)) :
    CappedMix S k x y := by
  let V := bulkAverage x '' (↑(S.powersetCard k) : Set (Finset ℕ))
  suffices hy : y ∈ convexHull ℝ V from
    (show convexHull ℝ V ⊆ {z | CappedMix S k x z} from
      convexHull_min (by rintro _ ⟨T,hT,rfl⟩; exact capped_average hk hT x)
        (capped_convex S k x)) hy
  by_contra hn
  obtain ⟨g,z,hg,hz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (((S.powersetCard k).finite_toSet.image _).isClosed_convexHull ℝ) hn
  obtain ⟨T,hT,hh⟩ := h (fun i => g (Pi.single i 1))
  rw [row_functional,row_functional] at hh
  exact (not_le_of_gt ((hg (bulkAverage x T) (subset_convexHull ℝ _ ⟨T,hT,rfl⟩)).trans hz)) hh

theorem RowWins.diffuse (h : RowWins ε c l r U S (fun w => t*rowSize w))
    (hm : 0 < m) (hs : S ⊆ fullWindow ε U)
    {F : Finset ℕ} (hk : (F.card:ℝ) + k ≤ c*(fullWindow ε U).card)
    {x : ℕ → Fin m → ℝ} (hx : FitsReadings l (S \ F) r x v)
    {y : Fin m → ℝ} (hy : ∀ i, |y i|+v ≤ t * meshScale 1 (r^4)) :
    CappedMix (S \ F) (k+1) x y := by
  apply capped_separate (Nat.succ_pos k)
  intro w
  obtain ⟨T,hT,hge⟩ := h.retain hm hs hk hx hy w
  refine ⟨T,hT,average_ge ?_ hge⟩
  rw [(mem_powersetCard.mp hT).2]
  exact Nat.succ_pos k

theorem RowWins.dispersed (hm : 0 < m) (hs : S ⊆ fullWindow ε U)
    (h : RowWins ε c l r U S (fun w => t*rowSize w)) :
    Dispersed ε c t l r U S := by
  intro F k hk x e he hx y hy
  exact ⟨h.resilient hm hs F (le_trans (by simp) hk) x e he hx y hy,h.diffuse hm hs hk hx hy⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end
