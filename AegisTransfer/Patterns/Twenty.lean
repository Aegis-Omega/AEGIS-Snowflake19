/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Spectrum

/-! A new minimum-by-inclusion obstruction appears at 20. This word has
eight spectral terms, so a 4-frequency obstruction cannot be proportional to it. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 470000
set_option maxRecDepth 22000

open Stars

/-- Fourier coefficients of (1+X₀)(1+X₁+X₂+X₄). -/
def octet : Finset L := {0,5,3,8,17,9,16,6}
def binaryWord (A : Finset L) (x : L) : ℤ := if x ∈ A then 1 else 0
def twenty : Finset H := {0,2,4,8,10,12,16,22,24,30,32,34,36,40,42,44,48,54,56,62}

theorem twenty_points : twenty.card = 20 ∧ octet.card = 8 ∧
    ∀ s, s ∈ twenty ↔ zband (binaryWord octet) s ≠ 0 := by decide

theorem band_invert (n : L → ℤ) (x : L) :
    ∑ s, wint s (thin x) * zband n s = 64 * n x := by
  have h := inverse_general thin_injective (fun y => (n y:ℝ)) x
  simp only [← wint_real,← zband_cast] at h
  exact_mod_cast h

theorem equal_spectra {M : Finset H} (hc : M.card ≤ 23) {m n : L → ℤ}
    (hm : ∀ s ∉ M, zband m s = 0) (hn : ∀ s ∉ M, zband n s = 0)
    (u : H) (x : L) :
    m x * zband n u = zband m u * n x := by
  have he (s : H) : zband m s * zband n u = zband m u * zband n s := by
    have e := proportional23 hc (int_word m) (int_word n)
      (fun i hi => by rw [hm i hi,Int.cast_zero]) (fun i hi => by rw [hn i hi,Int.cast_zero]) s u
    exact_mod_cast e
  have h (s : H) : (wint s (thin x) * zband m s) * zband n u =
      zband m u * (wint s (thin x) * zband n s) := by
    rw [mul_assoc,he];ring
  have hh := sum_congr (s₁:=univ) (s₂:=univ) rfl fun s _ => h s
  rw [← sum_mul,← mul_sum,band_invert,band_invert] at hh
  linarith

theorem miss_four : ¬ FourLost twenty := by
  rintro ⟨T,hT,u,he⟩
  let n : L → ℤ := fun x => if x ∈ T then wint u (thin x) else 0
  have hx (s : H) : zband n s = imbalance T u s := by
    simp only [zband,n,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
      imbalance,wint_mix]
  have hn (s : H) (hs : s ∉ twenty) : zband n s = 0 := by
    rw [hx]
    exact Classical.byContradiction fun h => hs (he (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hm (s : H) (hs : s ∉ twenty) : zband (binaryWord octet) s = 0 :=
    Classical.byContradiction fun h => hs ((twenty_points.2.2 s).mpr h)
  obtain ⟨x,hx₁,hx₂⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < octet.card by rw [hT,twenty_points.2.1];decide)
  have ne : zband n u = 4 := by
    have hw (x : L) : wint 0 (thin x) = 1 := by
      exact_mod_cast (wint_real _ _).trans (zero_W _)
    simp [hx,imbalance,hw,hT]
  have h := equal_spectra (show twenty.card ≤ 23 by rw [twenty_points.1];decide) hm hn u x
  simp [binaryWord,hx₁,ne,n,hx₂] at h

theorem minimal20 : twenty.card = 20 ∧ ¬ Separates twenty ∧ ¬FourLost twenty ∧
    ∀ S : Finset H, S ⊂ twenty → Separates S := by
  obtain ⟨hc,_,hz⟩ := twenty_points
  have hno := miss_four
  refine ⟨hc,?_,hno,?_⟩
  · intro h
    have h0 (i : H) (hi : i ∉ twenty) : zband (binaryWord octet) i = 0 :=
      Classical.byContradiction fun e => hi ((hz i).mpr e)
    have h1 := h _ (int_word (binaryWord octet))
      (fun i hi => by rw [h0 i hi,Int.cast_zero]) 0
    exact (hz 0).mp (by decide) (by exact_mod_cast h1)
  · intro S hS
    by_contra he
    have hl := card_lt_card hS
    obtain ⟨T,hT,u,hi⟩ := (four19 (show S.card ≤ 19 by omega)).mp he
    exact hno ⟨T,hT,u,hi.trans hS.1⟩

end AegisOmega.Transfer
