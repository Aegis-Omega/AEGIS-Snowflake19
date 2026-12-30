/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Mixtures

/-! Uniform cell control with one fixed system of weights. -/

@[expose] public section

/- AegisSieveFormFixedV1 -/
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
variable {F : Fin m → Fin m → ℝ} {V₀ : ℕ → Fin m → ℝ}

lemma RowWins.trim {T : Finset ℕ} [∀ i, NeZero (l i)]
    {a : (Fin m → ℝ) → ℝ} (h : RowWins ε (c+δ) l r U S a) (hδ : 0 ≤ δ)
    (hS : S ⊆ fullWindow ε U) (hT : DensePart δ T S) : RowWins ε c l r U T a := by
  intro w hw
  obtain ⟨E,hE,he,hg⟩ := h w hw
  have hcard : ((E ∪ T).card:ℝ)+(E ∩ T).card = E.card + (T.card:ℝ) := by
    exact_mod_cast card_union_add_card_inter E T
  have hle : ((E ∪ T).card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card (union_subset hE hT.1))
  have hs : (S.card:ℝ) ≤ (fullWindow ε U).card := Nat.cast_le.mpr (card_le_card hS)
  refine ⟨E ∩ T,inter_subset_right,?_,fun d hd => hg d (mem_inter.mp hd).1⟩
  linarith only [hcard,hle,hT.2,he,mul_le_mul_of_nonneg_left hs hδ]

lemma controlled_trim (hs : S.Nonempty)
    (hv : 0 < v)
    (hf : ∀ i : Fin 64, ∃ E : Finset ℕ, DensePart (1/2560000) E S ∧
      ∀ d ∈ E, tracksCell baguaLevel i S r N v d) :
    ∃ T : Finset ℕ, DensePart (1/20000) T S ∧ Controlled r (6*v) T := by
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hh : ((1-1/20000:ℝ)+(univ:Finset (Fin 64)).card*(1/2560000:ℝ))*S.card < S.card := by
    rw [card_univ,Fintype.card_fin]
    push_cast
    linarith
  obtain ⟨T,ht,hc,hh'⟩ := meet_all univ (fun i => tracksCell baguaLevel i S r N v)
    (fun i _ => hf i) Subset.rfl hh
  refine ⟨T,⟨ht,hc.le⟩,?_⟩
  intro d hd _ i p p'
  have h := (hh' d hd i (mem_univ i)).2
  have h₁ := cell_near h hv p
  have h₂ := cell_near h hv p'
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormOscillationV1 -/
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
variable {F : Fin m → Fin m → ℝ} {V₀ : ℕ → Fin m → ℝ}

theorem OnOneCell.control.{u} {G : ℝ → ℕ → ℕ → Finset ℕ → Prop}
    (h : OnOneCell.{u} ε baguaLevel G) (hv : 0 < v) :
    OnOneCell.{u} ε baguaLevel fun c r U S => G c r U S ∧
      ∃ T : Finset ℕ, DensePart (1/20000) T S ∧ Controlled r (6*v) T := by
  obtain ⟨c,δ,C,L,W,hc,hc',hd,hd',hC,hL,hW,h⟩ := h
  obtain ⟨K,hK⟩ := power_cap
  obtain ⟨k₀,hb⟩ := row_budget hW.le (δ:=1/2560000) (by norm_num) hv K baguaLevel
  let a := max k₀ 16
  refine ⟨c,δ,C,L,W,hc,hc',hd,hd',hC,hL,hW,?_⟩
  intro Q hQ
  obtain ⟨T,R,hT,hR,h⟩ := h Q hQ
  refine ⟨T,R,hT,hR,?_⟩
  intro σ H β γ hs hH hβ hγ hγ'
  obtain ⟨A,B,V,Z,hA,hB,hV,hZ,h⟩ := h σ H β γ hs hH hβ hγ hγ'
  refine ⟨A,B,V,Z,hA,hB,hV,hZ,?_⟩
  have hu := (tendsto_rpow_atTop hγ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,short_fourths one_pos,hb B hB.le,eventually_ge_atTop 18480,
    eventually_ge_atTop a] with r hr hy hb' hx ha
  have hpow := Nat.le_self_pow (by decide : (4:ℕ)≠0) r
  have hY : (r+1)^4 ≤ a*r^4 := by
    calc
      _ ≤ (2*r)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16*r^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)
  filter_upwards [hr,eventually_ge_atTop (a*r^4),
    hu.eventually_ge_atTop (Real.sqrt (↑(r^4:ℕ):ℝ))] with U hU hau hgam
  intro ι I P f hf N hn hN
  obtain ⟨S,hS,hi,hvar,hrows,hf',hg⟩ := hU ι I P f hf N hn hN
  refine ⟨S,hS,hi,hvar,hrows,hf',hg,controlled_trim (N:=a*r^4) hS.live hv ?_⟩
  intro i
  have hcost := hb' a U (le_max_left _ _) (ha.trans hpow) γ hgam i
  obtain ⟨E,hE,hh⟩ := dense_peak hK (baguaLevel i) (hx.trans hpow) hy.1 hY hau
    (by simpa only [one_mul] using hy.2.2) hs hH hW.le (by norm_num : (0:ℝ) < 1/2560000)
    (mul_pos hv (meshScale_pos (show 1 < r^4 by omega))).le hcost
    hS.average (fun d hd _ => ((hi d hd).2 _ (hQ i)).1)
  exact ⟨E,hE,fun d hd => ⟨hE.1 hd,hh d hd⟩⟩

theorem h64_controlled.{u} (he : 0 < ε) (ht : 0 < t) :
    OnOneCell.{u} ε baguaLevel fun _ r U S =>
      ∃ T : Finset ℕ, DensePart (1/20000) T S ∧ Controlled r t T ∧
        RowWins ε (49/100) baguaLevel r U T (fun w => 1/7100000 * rowSize w) := by
  have h : 2*(49/100 + 1/20000:ℝ) + 2268*(1/7100000)*Real.sqrt 3840 < 1 := by
    linarith only [show Real.sqrt 3840 ≤ 62 from Real.sqrt_le_iff.mpr (by norm_num)]
  have hh := h64_rows.{u} he (by norm_num) (by norm_num) h
  apply (hh.control (show 0 < t/6 by positivity)).post
  rintro _ _ _ r U S _ hs ⟨hq,T,hT,hct⟩
  rw [show 6*(t/6) = t by ring] at hct
  exact ⟨T,hT,hct,hq.trim (by norm_num) hs hT⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormReadingsV1 -/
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
variable {F : Fin m → Fin m → ℝ} {V₀ : ℕ → Fin m → ℝ}

lemma bary_at (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ → Fin m → ℝ) (i : Fin m) :
    bary S a x i = ∑ d ∈ S, a d * x d i := by
  simp only [bary,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem bary_walsh (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ → Fin 64 → ℝ) :
    bary S a (fun d => baguaAverage (x d)) = baguaAverage (bary S a x) := by
  ext i
  simp only [bary_at,baguaAverage,←mul_div_assoc,←Finset.sum_div,mul_sum]
  rw [sum_comm]
  exact congrArg (· / (64:ℝ)) (sum_congr rfl fun s _ =>
    sum_congr rfl fun d _ => mul_left_comm _ _ _)

lemma average_bdd {x y : Fin 64 → ℝ} (h : ∀ i, |x i-y i| ≤ B) (s : Fin 64) :
    |baguaAverage x s - baguaAverage y s| ≤ B := by
  rw [baguaAverage,baguaAverage,←sub_div,←sum_sub_distrib,abs_div,abs_of_pos (by norm_num : (0:ℝ)<64)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<64)).mpr
  apply le_trans (abs_sum_le_sum_abs _ _)
  have he : B*64 = ∑ _ : Fin 64, B := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin];push_cast;ring
  rw [he]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sub,abs_mul,bagua_abs,one_mul]
  exact h i

lemma bary_shift {x y : ℕ → Fin m → ℝ} {a : ℕ → ℝ}
    (ha : ∀ d, 0 ≤ a d) (ht : ∑ d ∈ S, a d = 1)
    (hx : ∀ d ∈ S, ∀ i, |x d i - y d i| ≤ B) (i : Fin m) :
    |bary S a x i - bary S a y i| ≤ B := by
  rw [bary_at,bary_at,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ d ∈ S, a d*B) ?_ ?_)
  · exact sum_le_sum fun d hd => by
      rw [←mul_sub,abs_mul,abs_of_nonneg (ha d)]
      exact mul_le_mul_of_nonneg_left (hx d hd i) (ha d)
  · rw [←sum_mul,ht,one_mul]

lemma Controlled.move {T : Finset ℕ} (h : Controlled r t T)
    (hs : T ⊆ fullWindow ε U) (hS : S ⊆ T)
    (p p' : ℕ → Fin 64 → CellPick r) (a : ℕ → ℝ) (ha : ∀ d, 0 ≤ a d)
    (ht : ∑ d ∈ S, a d = 1) (i : Fin 64) :
    |bary S a (actualRead baguaLevel r p) i -
      bary S a (actualRead baguaLevel r p') i| ≤ t*meshScale 1 (r^4) := by
  apply bary_shift ha ht _ i
  intro d hd j
  have hp := (in_full.mp (hs (hS hd))).2.2.1
  let _ : Fact d.Prime := ⟨hp⟩
  simp only [actualRead,hp,dite_true]
  exact h d (hS hd) j (p d j) (p' d j)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormStableV1 -/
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
variable {F : Fin m → Fin m → ℝ} {V₀ : ℕ → Fin m → ℝ}

lemma tracks_average {a : ℕ → ℝ} {x : ℕ → Fin 64 → ℝ} {y : Fin 64 → ℝ}
    (h : ∀ i, |bary S a x i - y i| ≤ b) : TracksAverage S a x y b := by
  exact ⟨h,fun s => by rw [bary_walsh];exact average_bdd h s⟩

theorem Controlled.fixed_law (h : Controlled r t S) (hs : S ⊆ fullWindow ε U)
    (hw : RowWins ε (49/100) baguaLevel r U S (fun w => 1/7100000 * rowSize w)) :
    FixedAverages ε t r U S := by
  intro F hF p₀ y hy
  let k := ⌊(49/100:ℝ)*(fullWindow ε U).card⌋₊
  have hf : F.card ≤ k := Nat.le_of_lt_succ hF
  have hsum : (F.card:ℝ) + ↑(k-F.card) ≤ 49/100*(fullWindow ε U).card := by
    rw [←Nat.cast_add,Nat.add_sub_of_le hf]
    exact Nat.floor_le (by positivity)
  obtain ⟨a,ha,ha',h1,h2⟩ := hw.diffuse (by decide) hs hsum (actual_fit _ _ p₀ _)
    (y:=y) (fun i => (add_zero _).le.trans (hy i))
  have h0 : bary (S \ F) a (actualRead baguaLevel r p₀) = y := h2
  rw [show witnessCount ε U - F.card = k-F.card+1 by change k+1-_= _;omega]
  refine ⟨a,ha,ha',h1,h0,by rw [bary_walsh,h0],?_⟩
  intro p
  exact tracks_average fun i => by
    rw [←h0]
    exact h.move hs sdiff_subset p p₀ a (fun d => (ha d).1) h1 i

theorem h64_fixed.{u} (he : 0 < ε) (ht : 0 < t) :
    OnOneCell.{u} ε baguaLevel fun _ r U S =>
      ∃ T : Finset ℕ, DensePart (1/20000) T S ∧ Controlled r t T ∧
        Dispersed ε (49/100) (1/7100000) baguaLevel r U T ∧ FixedAverages ε t r U T := by
  apply (h64_controlled.{u} he ht).post
  rintro _ _ _ r U S _ hs ⟨T,hT,hc,hw⟩
  have h : T ⊆ fullWindow ε U := hT.1.trans hs
  exact ⟨T,hT,hc,hw.dispersed (by decide) h,hc.fixed_law h hw⟩

end AegisOmega.KernelMean.Packet.Dyadic
end
end
