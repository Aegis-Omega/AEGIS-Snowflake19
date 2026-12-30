/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Universal

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

/-- Real inputs at the surviving positions determine coefficients
in quarter units as soon as those surviving values are integers. -/
theorem integral_repair {F : Finset H} (hf : F.card ≤ 15)
    {z : H → ℝ} (h : ∀ s ∉ F, ∃ n : ℤ, z s = (n:ℝ)) (d : ℕ) (x : L) :
    ∃ k : ℤ, 4 * iterateRead F hf z d x = (k:ℝ) := by
  induction d generalizing x with
  | zero => exact ⟨0,by simp [iterateRead]⟩
  | succ d ih =>
    let s := startAt F hf x
    let a := fstBit x
    let b := sndBit x
    have hh := (mem_filter.mp (intact_start F hf x)).2
    obtain ⟨v,hv⟩ := h s hh.1
    obtain ⟨u,hu⟩ := h (mix a s) hh.2.1
    obtain ⟨r,hr⟩ := h (mix b s) hh.2.2.1
    obtain ⟨t,ht⟩ := h (mix (mix a b) s) hh.2.2.2
    let q := v + wint a (thin x) * u + wint b (thin x) * r +
      wint a (thin x) * wint b (thin x) * t
    have hq : squareRead x s z = (q:ℝ) := by
      dsimp only [squareRead,coeff,q]
      push_cast
      rw [hv,hu,hr,ht,wint_real,wint_real]
    choose n hn using ih
    refine ⟨wint s (thin x) * (q - ∑ y ∈ (above x).erase x, wint s (thin y) * n y),?_⟩
    rw [iterateRead]
    dsimp only
    push_cast
    simp only [wint_real,← hn]
    change 4 * (W s (thin x) * (squareRead x s z / 4 - _)) = _
    rw [hq]
    simp_rw [← mul_assoc, mul_comm _ (4:ℝ), mul_assoc, ← mul_sum]
    ring

def zband (n : L → ℤ) (s : H) := ∑ x, wint s (thin x) * n x

theorem zband_cast (n : L → ℤ) (s : H) :
    (zband n s : ℝ) = band thin (fun x => (n x:ℝ)) s := by
  simp [zband,band,wint_real]

theorem cast_word (v : L → ℝ) : Word (fun s => (band thin v s:ℂ)) := by
  refine ⟨fun x => (v x : ℂ),?_⟩
  funext s
  simp [band,wave]

/-- Normalize a sparse witness. The number of exceptional positions is
at most twice the support bound minus 32, hence at most 14. -/
theorem sparse_integer_bound {M : Finset H} (hc : M.card ≤ 23) (hn : ¬ Separates M) :
    ∃ n : L → ℤ, (∀ s ∉ M, zband n s = 0) ∧
      ∃ G ⊆ M, 32 ≤ M.card + G.card ∧ ∀ s ∈ G, zband n s = 4 ∨ zband n s = -4 := by
  obtain ⟨v,⟨x,hx⟩,hs⟩ := real_witness hn
  have h1 : ∃ s : H, (band thin v s:ℂ) ≠ 0 := by
    by_contra! h
    have h' (s : H) := Complex.ofReal_eq_zero.mp (h s)
    have he := inverse_general thin_injective v x
    simp only [h',mul_zero,sum_const_zero] at he
    exact hx (by linarith)
  have h0 (i : H) (hi : i ∉ M) : (band thin v i:ℂ) = 0 := by rw [hs _ hi,Complex.ofReal_zero]
  obtain ⟨k,hk,G,hG,hc',hsign⟩ := many_signs (cast_word v) h0 h1
  have hg : 32 ≤ M.card + G.card := by omega
  have hk' : k.re ≠ 0 := by
    obtain ⟨s,he⟩ := card_pos.mp (show G.card > 0 by omega)
    rcases hsign s he with h|h
    · rw [← h] at hk ⊢
      exact Complex.ofReal_ne_zero.mp hk
    · have h' : k = -(band thin v s:ℂ) := by rw [h,neg_neg]
      rw [h'] at hk ⊢
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mp (neg_ne_zero.mp hk))
  let w := fun y => v y / k.re
  have hw (s : H) : band thin w s = band thin v s / k.re := by
    simp [band,w,Finset.sum_div,mul_div_assoc]
  have hwg (s : H) (h : s ∈ G) : band thin w s = 1 ∨ band thin w s = -1 := by
    rw [hw]
    rcases hsign s h with e|e
    · left
      have h' := congrArg Complex.re e
      rw [Complex.ofReal_re] at h'
      rw [h', div_self hk']
    · right
      have h' := congrArg Complex.re e
      rw [Complex.ofReal_re,Complex.neg_re] at h'
      rw [h',neg_div,div_self hk']
  have hw0 (s : H) (h : s ∉ M) : band thin w s = 0 := by rw [hw,hs s h,zero_div]
  have hf : (M \ G).card ≤ 15 := by rw [card_sdiff_of_subset hG];omega
  have hz (s : H) (he : s ∉ M \ G) : ∃ m : ℤ, band thin w s = (m:ℝ) := by
    by_cases h : s ∈ M
    · rcases hwg s (by by_contra h';exact he (mem_sdiff.mpr ⟨h,h'⟩)) with hh|hh
      · exact ⟨1,by simpa using hh⟩
      · exact ⟨-1,by simpa using hh⟩
    · exact ⟨0,by simpa using hw0 s h⟩
  have eu : iterateRead (M \ G) hf (band thin w) 3 = w :=
    repair_exact hf (fun _ _ => rfl)
  choose n hN using integral_repair hf hz 3
  rw [eu] at hN
  have hband (s : H) : (zband n s : ℝ) = 4 * band thin w s := by
    rw [zband_cast]
    simp only [band,← hN,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨n,fun s h => ?_,G,hG,hg,fun s h => ?_⟩
  · have e := hband s
    rw [hw0 s h,mul_zero] at e
    exact_mod_cast e
  · have e := hband s
    rcases hwg s h with h'|h'
    · left;rw [h',mul_one] at e;exact_mod_cast e
    · right;rw [h',mul_neg_one] at e;exact_mod_cast e

theorem sparse_integer {M : Finset H} (hc : M.card ≤ 17) (hn : ¬ Separates M) :
    ∃ n : L → ℤ, (∀ s ∉ M, zband n s = 0) ∧
      ∃ G ⊆ M, 15 ≤ G.card ∧ ∀ s ∈ G, zband n s = 4 ∨ zband n s = -4 := by
  obtain ⟨n,h0,G,hG,hc',he⟩ := sparse_integer_bound (by omega : M.card ≤ 23) hn
  exact ⟨n,h0,G,hG,by omega,he⟩

end AegisOmega.Transfer
