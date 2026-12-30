/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Directions

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

def score (S : Finset H) (t : H) := ∑ s ∈ S, wint s t

theorem wint_zero (s : H) : wint s 0 = 1 := by
  exact_mod_cast (show (wint s 0:ℝ) = 1 by rw [wint_real,W_zero])

theorem score_all (t : H) : score univ t = if t = 0 then 64 else 0 := by
  have h := W_sum t
  simp_rw [← wint_real] at h
  by_cases he : t = 0
  · rw [ite_eq_left he]
    rw [ite_eq_left he] at h
    unfold score;exact_mod_cast h
  · rw [ite_eq_right he]
    rw [ite_eq_right he] at h
    unfold score;exact_mod_cast h

/-- A tile has exactly four nonzero unnormalized Walsh coefficients.
They recover its two defining signs and its direction. -/
theorem score_tile (p : Key) (t : H) :
    4 * score (tile p) t = score univ t +
       tone p.2.1 * score univ (mix (axisA p.1) t) +
       tone p.2.2 * score univ (mix (axisB p.1) t) +
       tone p.2.1 * tone p.2.2 * score univ (mix (axisC p.1) t) := by
  unfold score tile
  rw [sum_filter]
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [axisC,wint_right]
  obtain ⟨i,a,b⟩ := p
  dsimp only
  rcases wint_cases s (axisA i) with hx|hx <;>
    rcases wint_cases s (axisB i) with hy|hy <;>
    cases a <;> cases b <;> simp [hx,hy,tone] <;> ring

theorem size_tile (p : Key) : (tile p).card = 16 := by
  obtain ⟨ha,hb,hc,_⟩ := axes_data p.1
  have h := score_tile p 0
  simp only [score_all,mix_zero,ha,hb,hc,↓reduceIte,mul_zero,add_zero] at h
  simp only [score,wint_zero,sum_const,nsmul_eq_mul,mul_one] at h
  omega

theorem score_a (p : Key) : score (tile p) (axisA p.1) = 16 * tone p.2.1 := by
  have he : ∀ s ∈ tile p, wint s (axisA p.1) = tone p.2.1 := fun s h => (mem_filter.mp h).2.1
  rw [score, sum_congr rfl he, sum_const, size_tile]
  simp

theorem score_b (p : Key) : score (tile p) (axisB p.1) = 16 * tone p.2.2 := by
  have he : ∀ s ∈ tile p, wint s (axisB p.1) = tone p.2.2 := fun s h => (mem_filter.mp h).2.2
  rw [score,sum_congr rfl he,sum_const,size_tile]
  simp

theorem score_vanish (p : Key) {t : H} (hn : t ≠ 0) (ht : ¬ bearing p.1 t) :
    score (tile p) t = 0 := by
  simp only [bearing,not_or] at ht
  have h := score_tile p t
  simp only [score_all,hn,mix_eq_zero,Ne.symm ht.1,Ne.symm ht.2.1,Ne.symm ht.2.2,
    ↓reduceIte,mul_zero,add_zero] at h
  omega

theorem tile_is_pattern (p : Key) : ∃ u, pattern (entries p.1) u = tile p := by
  obtain ⟨u,hu⟩ := card_pos.mp (show (tile p).card > 0 from by rw [size_tile];decide)
  exact ⟨u,pattern_tile p.1 (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2⟩

theorem four_iff_tile {M : Finset H} (hm : M.card ≤ 17) :
    FourLost M ↔ ∃ p : Key, tile p ⊆ M := by
  rw [palette hm]
  constructor
  · rintro ⟨i,u,h⟩
    have ht (t : H) : ∃ a, wint u t = tone a := by
      rcases wint_cases u t with h'|h'
      · exact ⟨false,h'⟩
      · exact ⟨true,h'⟩
    obtain ⟨a,ha⟩ := ht (axisA i)
    obtain ⟨b,hb⟩ := ht (axisB i)
    exact ⟨(i,a,b),by rwa [← pattern_tile i ha hb]⟩
  · rintro ⟨p,h⟩
    obtain ⟨u,hu⟩ := tile_is_pattern p
    exact ⟨p.1,u,by rwa [hu]⟩

end AegisOmega.Transfer
