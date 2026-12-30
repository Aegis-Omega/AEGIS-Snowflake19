/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Catalogue

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

theorem balanced (s a b c d : H) (h : W s a + (W s b + (W s c + W s d)) = 0) :
    W s (mix (mix a b) (mix c d)) = 1 := by
  simp only [W_mix]
  rcases sign_cases s a with h1|h1 <;> rcases sign_cases s b with h2|h2 <;>
    rcases sign_cases s c with h3|h3 <;> rcases sign_cases s d with h4|h4 <;>
    norm_num [h1,h2,h3,h4] at h <;> norm_num [h1,h2,h3,h4]

theorem too_many_ones {M : Finset H} (hm : M.card ≤ 17) (u t : H)
    (h : ∀ s ∉ M, W (mix s u) t = 1) : t = 0 := by
  by_contra ht
  have hu : ∑ s, W (mix s u) t = 0 := by
    simp only [mix_W,← sum_mul,W_sum,ht,↓reduceIte,zero_mul]
  have h1 (s : H) : (1:ℝ) - (if s ∈ M then 2 else 0) ≤ W (mix s u) t := by
    by_cases hs : s ∈ M
    · rcases sign_cases (mix s u) t with h'|h' <;> norm_num [hs,h']
    · simp [hs,h s hs]
  have h2 := sum_le_sum (s:=univ) (fun i _ => h1 i)
  rw [hu,sum_sub_distrib,← sum_filter] at h2
  have hh : (M.card:ℝ) ≤ 17 := by exact_mod_cast hm
  simp [H] at h2
  linarith

theorem pattern_plane {M : Finset H} (hm : M.card ≤ 17)
    {x y z w : L} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {u : H} (he : pattern {x,y,z,w} u ⊆ M) :
    mix (thin x) (thin y) = mix (thin z) (thin w) := by
  apply (mix_eq_zero _ _).mp
  apply too_many_ones hm u
  intro s hs
  have hh : imbalance {x,y,z,w} u s = 0 := by
    by_contra hn
    exact hs (he (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have rr := congrArg (fun i : ℤ => (i:ℝ)) hh
  apply balanced
  simpa [imbalance,wint_real,hxy,hxz,hxw,hyz,hyw,hzw] using rr

theorem palette {M : Finset H} (hm : M.card ≤ 17) :
    FourLost M ↔ ∃ i : Index71, ∃ u, pattern (entries i) u ⊆ M := by
  constructor
  · rintro ⟨T,hT,u,h⟩
    obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := card_eq_four.mp hT
    have hq := pattern_plane hm hxy hxz hxw hyz hyw hzw h
    have hw : fourth x y z = w.val := by
      rw [fourth,hq,mix_comm _ (thin z),mix_cancel,tag_thin]
    have hi := triples_covered x y z hxy hxz hyz
      (by rw [hw]; exact ZMod.val_lt w)
    rw [hw,ZMod.natCast_zmod_val] at hi
    exact ⟨slot x y z,u,by rwa [← hi]⟩
  · rintro ⟨i,u,h⟩
    exact ⟨entries i,(checked_quartets i).1,u,h⟩

end AegisOmega.Transfer
