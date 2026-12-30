/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.RankTwo

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

/-- With no visible scalar kernel, all two-index data can be recovered
by applying the same separation twice. -/
theorem rectangle_zero {M : Finset H} (hm : Separates M) {Z : H → H → ℂ}
    (hb : Block Z) (hz : ∀ s ∉ M, ∀ t ∉ M, Z s t = 0) : ∀ s t, Z s t = 0 :=
  fun s => hm _ (hb.2 s) fun t ht => hm _ (hb.1 t) (fun u hu => hz u hu t ht) s

theorem word_star {u : H → ℂ} (hu : Word u) : Word (fun t => star (u t)) := by
  obtain ⟨v,rfl⟩ := hu
  refine ⟨fun x => star (v x),?_⟩
  funext s
  simp [wave,star_sum,mul_comm]

/-- Only a single real square profile can remain invisible off the diagonal.
This identity applies even to non-Hermitian blocks and to complex words. -/
theorem quiet_profile {M : Finset H} (hc : UniquePivot M) (hm : Separates M)
    {Z : H → H → ℂ} (hb : Block Z) (hq : Quiet M Z)
    {s : H} (hs : s ∉ M) (hne : Z s s ≠ 0) (f : H) :
    star (Z s s) * Z f f = Z f s * star (Z f s) := by
  have ls : lone M s (Z s) := ⟨hs,hne,hb.2 s,fun i hi h => hq s hs i hi (Ne.symm h)⟩
  have hz (u : H) (hu : u ∉ M) (hus : u ≠ s) : Z f u = 0 := by
    have h0 : Z u u = 0 := by
      by_contra hn
      exact hus (hc (z := Z u)
        ⟨hu,hn,hb.2 u,fun i hi h => hq u hu i hi (Ne.symm h)⟩ ls)
    refine hm _ (hb.1 u) ?_ f
    intro t ht
    by_cases he : t = u
    · rwa [he]
    · exact hq t ht u hu he
  apply sub_eq_zero.mp
  refine hm _ (word_mul_sub (hb.2 f) (word_star (hb.1 s)) (star (Z s s)) (Z f s)) ?_ f
  intro u hu
  by_cases h : u = s
  · rw [h];ring
  · simp [hz u hu h, hq u hu s hs h]

/-- Which one-coordinate words are still detected by a diagonal observation? -/
def Sees (M : Finset H) (T : Mixer) :=
  ∀ (s : H) (z : H → ℂ), lone M s z → ∃ u ∉ M, T (fun t => z t * star (z t)) u ≠ 0

/-- A necessary and sufficient test on the diagonal operation.
The criterion itself imposes no stochastic, positivity or linearity axiom. -/
theorem profile_of_unique {M : Finset H} (hc : UniquePivot M) (hm : Separates M)
    {T : Mixer} (hT : Homogeneous T) : Detects M T ↔ Sees M T := by
  constructor
  · intro hd s z hz
    by_contra! h
    let Z := fun i j => z i * star (z j)
    have hb : Block Z := by
      refine ⟨fun t => ?_, fun i => word_multiple (word_star hz.2.2.1) (z i)⟩
      simpa [Z,mul_comm] using word_multiple hz.2.2.1 (star (z t))
    have hq : Quiet M Z := by
      intro i hi j hj hij
      by_cases his : i = s
      · subst i; simp [Z,hz.2.2.2 j hj (Ne.symm hij)]
      · simp [Z,hz.2.2.2 i hi his]
    exact mul_ne_zero hz.2.1 (star_ne_zero.mpr hz.2.1) (hd Z hb hq h s s)
  · intro h Z hb hq hd
    apply rectangle_zero hm hb
    intro s hs t ht
    by_cases hst : s = t
    · subst t
      by_contra hn
      obtain ⟨u,hu,hne⟩ := h s (fun f => Z f s) ⟨hs,hn,hb.1 s,fun i hi hi' => hq i hi s hs hi'⟩
      have he : (fun f => Z f s * star (Z f s)) =
          fun f => star (Z s s) * Z f f :=
        funext fun f => (quiet_profile hc hm hb hq hs hn f).symm
      rw [he,hT,hd u hu,mul_zero] at hne
      exact hne rfl
    · exact hq s hs t ht hst

theorem profile_iff {M : Finset H} (hc : M.card ≤ 21) (hm : Separates M)
    {T : Mixer} (hT : Homogeneous T) : Detects M T ↔ Sees M T :=
  profile_of_unique (one_pivot21 hc) hm hT

theorem walk_sees (M : Finset H) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (k : ℕ) : Sees M (walk c k) := by
  intro s z h
  refine ⟨s,h.1,?_⟩
  have hn (t : H) : 0 ≤ (z t * star (z t)).re := by
    simp [Complex.mul_re]
    nlinarith [sq_nonneg (z t).re,sq_nonneg (z t).im]
  have hp : 0 < (z s * star (z s)).re := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr h.2.1
  have h0 := walk_stay hc hc1 k (fun t => z t * star (z t)) hn s
  intro hz
  rw [hz,Complex.zero_re] at h0
  exact not_lt_of_ge h0 (by positivity)

end AegisOmega.Transfer
