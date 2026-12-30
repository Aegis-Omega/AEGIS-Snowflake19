/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Energy

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

/-- A binary test on four permitted frequencies. A translate of this set
is precisely the set where the four Walsh signs fail to balance. -/
def imbalance (T : Finset L) (u s : H) :=
  ∑ x ∈ T, wint (mix s u) (thin x)

def pattern (T : Finset L) (u : H) := univ.filter fun s => imbalance T u s ≠ 0

def FourLost (M : Finset H) :=
  ∃ T : Finset L, T.card = 4 ∧ ∃ u : H, pattern T u ⊆ M

theorem wint_mix (s u i : H) : wint (mix s u) i = wint s i * wint u i := by
  exact_mod_cast (show (wint (mix s u) i:ℝ) = (wint s i:ℝ) * (wint u i:ℝ) by
    simp only [wint_real,mix_W])

theorem point_eq {n : L → ℤ} {u : H} (hu : zband n u = 4)
    (hc : cost19 n = 4) (x : L) :
    n x = 0 ∨ n x = wint u (thin x) := by
  have h : wint u (thin x) * n x = n x ^ 2 := by
    apply (le_trans (le_abs_self _) (signed_small _ _ (wint_sq u (thin x)))).eq_of_not_lt
    intro h1
    have hm : zband n u < cost19 n := sum_lt_sum
      (fun _ _ => (le_abs_self _).trans (signed_small _ _ (wint_sq _ _)))
      ⟨x,mem_univ _,h1⟩
    omega
  by_cases hx : n x = 0
  · exact Or.inl hx
  · rw [sq] at h
    exact Or.inr (mul_right_cancel₀ hx h.symm)

theorem pattern_normal {n : L → ℤ} {u : H} (hu : zband n u = 4) (hc : cost19 n = 4) :
    ∃ T : Finset L, T.card = 4 ∧ ∀ s : H, imbalance T u s = zband n s := by
  classical
  let T := univ.filter fun i => n i ≠ 0
  have hx (s : H) : imbalance T u s = zband n s := by
    rw [imbalance,show T = _ from rfl,sum_filter,zband]
    refine sum_congr rfl fun x _ => ?_
    rw [wint_mix]
    by_cases h : n x = 0
    · simp [h]
    · rw [ite_eq_left h,(point_eq hu hc x).resolve_left h]
  refine ⟨T,?_,hx⟩
  have h0 (i : H) : wint 0 i = 1 := by exact_mod_cast
    (show (wint 0 i:ℝ) = 1 by rw [wint_real,zero_W])
  have h := (hx u).trans hu
  simp [imbalance,h0] at h
  exact_mod_cast h

theorem pattern_of_loss {M : Finset H} (hc : M.card ≤ 17) (hn : ¬ Separates M) :
    FourLost M := by
  obtain ⟨n,h0,G,hg,hs,hp⟩ := sparse_integer hc hn
  have he := forced_cost hc h0 hg hs hp
  obtain ⟨u,hu⟩ := card_pos.mp (show G.card > 0 by omega)
  have h : ∃ m, cost19 m = 4 ∧ zband m u = 4 ∧ ∀ s ∉ M, zband m s = 0 := by
    rcases hp u hu with hh|hh
    · exact ⟨n,he,hh,h0⟩
    · have ha (s : H) : zband (-n) s = -zband n s := by simp [zband,sum_neg_distrib]
      refine ⟨-n,by simpa [cost19] using he,by rw [ha,hh,neg_neg],?_⟩
      exact fun s h' => by rw [ha,h0 s h',neg_zero]
  obtain ⟨m,hm,hu',he'⟩ := h
  obtain ⟨T,ht,hT⟩ := pattern_normal hu' hm
  refine ⟨T,ht,u,fun s h => ?_⟩
  by_contra hh
  exact (mem_filter.mp h).2 ((hT s).trans (he' s hh))

theorem loss_of_pattern {M : Finset H} (hm : FourLost M) : ¬ Separates M := by
  obtain ⟨T,ht,u,h⟩ := hm
  let v : L → ℝ := fun x => if x ∈ T then W u (thin x) else 0
  have he (s : H) : band thin v s = (imbalance T u s : ℝ) := by
    simp only [band,v,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
      imbalance,Int.cast_sum,wint_real,mix_W]
  intro hs
  have hz (i : H) (hi : i ∉ M) : (band thin v i:ℂ) = 0 := by
    have hz' : imbalance T u i = 0 := by
      by_contra hne
      exact hi (h (mem_filter.mpr ⟨mem_univ _,hne⟩))
    simp [he,hz']
  have hc := Complex.ofReal_eq_zero.mp (hs _ (cast_word v) hz u)
  simp [he,imbalance,wint_real,ht] at hc

/-- Exact classification for two more erasures beyond the worst-case threshold. -/
theorem loss_iff_four {M : Finset H} (hc : M.card ≤ 17) :
    ¬ Separates M ↔ FourLost M :=
  ⟨pattern_of_loss hc,loss_of_pattern⟩

theorem two_channels_four {M : Finset H} (hn : M.card ≤ 17) (b : Bool)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Collision thin b M c ↔ FourLost M :=
  (collision_iff (by omega : M.card ≤ 21) b hc hc1).trans (loss_iff_four hn)

end AegisOmega.Transfer
