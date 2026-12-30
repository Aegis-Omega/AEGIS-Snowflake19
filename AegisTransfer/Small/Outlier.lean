/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Multiplier

/-! Seven missing Fourier pairs exclude up to three exceptional sensors. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


def confined (z : H → ℂ) (r t : H) := ∀ s ∉ side r t, z s = 0

theorem pair_identity {z : H → ℂ} {r t : H} (hz : confined z r t) (u : H) :
    hat z (mix t u) = (W r t:ℂ) * hat z u := by
  unfold hat
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases he : s ∈ side r t
  · have h : W s t = W r t := by
      rw [← wint_real,← wint_real,mem_side.mp he]
    rw [W_mix,h,Complex.ofReal_mul,mul_assoc]
  · simp [hz _ he]

theorem pair_ne {z : H → ℂ} {r t : H} (hz : confined z r t) {u : H} (hu : hat z u ≠ 0) :
    hat z (mix t u) ≠ 0 := by
  rw [pair_identity hz u]
  exact mul_ne_zero (by rcases AegisOmega.Transfer.sign_cases r t with h|h <;> simp [h]) hu


/-- A single bit separates any two distinct points. -/
theorem distinguish_bit : ∀ a b : H, a ≠ b →
    ∃ h : H, weight h = 1 ∧ wint a h ≠ wint b h := by
  have e : ∀ u : H, u ≠ 0 → ∃ h : H, weight h = 1 ∧ wint u h = -1 := by decide
  intro a b hab
  obtain ⟨h,hh,hw⟩ := e (mix a b) (mt (mix_eq_zero _ _).mp hab)
  refine ⟨h,hh,fun he => ?_⟩
  rw [wint_mix,he,← pow_two,wint_sq] at hw
  omega

theorem companion {z : H → ℂ} (hz : hat z 0 = 0) {a u : H}
    (hu : hat z u = 0) (ha : a ∈ loc z) :
    ∃ b ∈ loc z, b ≠ a ∧ b ∈ side a u := by
  by_contra! hn
  have ht : ∑ s, ((W s u:ℂ) + W a u) * z s = 0 := by
    simp only [add_mul,sum_add_distrib,← mul_sum]
    have e : ∑ s, z s = 0 := by simpa [hat] using hz
    change hat z u + _ = 0
    rw [hu,e,mul_zero,add_zero]
  rw [sum_eq_single_of_mem a (mem_univ _)] at ht
  · exact mul_ne_zero (by
      rcases AegisOmega.Transfer.sign_cases a u with h|h <;>rw [h] <;> norm_num) (mem_loc.mp ha) ht
  · intro s _ hne
    by_cases hs : s ∈ loc z
    · have he := hn s hs hne
      rw [mem_side] at he
      rw [← wint_real,← wint_real]
      rcases wint_cases s u with h|h <;> rcases wint_cases a u with k|k <;>
        simp [h,k] at he ⊢
    · rw [not_ne_iff.mp (mt mem_loc.mpr hs),mul_zero]

/-- Three unknown values are determined by their mass and six signed first moments. -/
theorem three_points {z : H → ℂ} (hc : (loc z).card ≤ 3)
    (hz : ∀ u, weight u ≤ 1 → hat z u = 0) : ∀ s, z s = 0 := by
  intro a
  by_contra hn
  have ha := mem_loc.mpr hn
  have h0 := hz 0 (by decide)
  obtain ⟨b,hb,hba,_⟩ := companion h0 h0 ha
  obtain ⟨u,hu,h⟩ := distinguish_bit b a hba
  obtain ⟨c,hc',hca,hcu⟩ := companion h0 (hz u hu.le) ha
  obtain ⟨d,hd,hdb,hdu⟩ := companion h0 (hz u hu.le) hb
  rw [mem_side] at hcu hdu
  have hcb : c ≠ b := fun e => h (e ▸ hcu)
  have hda : d ≠ a := fun e => h (e ▸ hdu.symm)
  have hdc : d ≠ c := fun e => h (hdu.symm.trans ((congrArg (fun x => wint x u) e).trans hcu))
  have hle : ({d,c,b,a} : Finset H) ⊆ loc z := by
    simp [insert_subset_iff,ha,hb,hc',hd]
  have hcard : ({d,c,b,a} : Finset H).card = 4 := by
    simp [hdc,hdb,hda,hcb,hca,hba]
  have := card_le_card hle
  omega

theorem three_gap {z : H → ℂ} {S : Finset H} {r t : H}
    (hc : (S \ side r t).card ≤ 3) (hs : ∀ s ∉ S, z s = 0)
    (hh : ∀ h, weight h ≤ 1 → hat z (mix 63 h) = 0 ∧ hat z (mix t (mix 63 h)) = 0) :
    confined z r t := by
  let f := fun s => ((W s t:ℂ) - W r t) * W s 63 * z s
  have sub : loc f ⊆ S \ side r t := by
    intro s h
    have hn := mem_loc.mp h
    refine mem_sdiff.mpr ⟨Classical.byContradiction fun e => hn (by simp [f,hs s e]),fun he => hn ?_⟩
    have he' : W s t = W r t := by rw [← wint_real,← wint_real,mem_side.mp he]
    simp [f,he']
  have hzero : ∀ h, weight h ≤ 1 → hat f h = 0 := by
    intro h hw
    have e : hat z (mix t (mix 63 h)) - (W r t:ℂ) * hat z (mix 63 h) = 0 := by
      rw [(hh _ hw).1,(hh _ hw).2,mul_zero,sub_zero]
    rw [← e,hat,hat,hat,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only [f,W_mix,Complex.ofReal_mul];ring
  intro s hs'
  have hw : (W s t:ℂ) ≠ W r t := by
    intro e
    apply hs'
    rw [mem_side]
    rw [← wint_real,← wint_real] at e
    exact_mod_cast e
  have hn : (W s 63:ℂ) ≠ 0 := by rcases AegisOmega.Transfer.sign_cases s 63 with h|h <;>simp [h]
  exact (mul_eq_zero.mp (three_points ((card_le_card sub).trans hc) hzero s)).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hw) hn)

end AegisOmega.Transfer.Small
