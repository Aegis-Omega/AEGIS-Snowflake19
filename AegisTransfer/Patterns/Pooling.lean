/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Return

/-! Exactly when do individual square profiles certify every homogeneous diagonal mixer?
The converse uses a single linear mixer that adds the unmasked entries. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 350000
set_option maxRecDepth 22000

def pool (M : Finset H) : Mixer := fun d _ => ∑ s ∈ univ \ M, d s

theorem pool_homogeneous (M : Finset H) : Homogeneous (pool M) := by
  intro a d s
  exact (Finset.mul_sum _ _ _).symm

theorem pool_sees (M : Finset H) : Sees M (pool M) := by
  intro s z hz
  refine ⟨s,hz.1,?_⟩
  unfold pool
  rw [sum_eq_single_of_mem s (mem_sdiff.mpr ⟨mem_univ _,hz.1⟩)]
  · exact mul_ne_zero hz.2.1 (star_ne_zero.mpr hz.2.1)
  · intro t ht hne
    rw [hz.2.2.2 t (mem_sdiff.mp ht).2 hne,zero_mul]

theorem pool_separates {M : Finset H} (hd : Detects M (pool M)) : Separates M := by
  intro z hz h0 u
  let Z := fun s t => z s * z t
  have hb : Block Z :=
    ⟨fun t => by simpa only [Z,mul_comm (z t)] using word_multiple hz (z t),
      fun s => word_multiple hz (z s)⟩
  have hq : Quiet M Z := fun s hs _ _ _ => by simp only [Z,h0 s hs,zero_mul]
  have hh (s : H) (_ : s ∉ M) : pool M (fun t => Z t t) s = 0 :=
    sum_eq_zero fun t ht => by simp only [Z,h0 t (mem_sdiff.mp ht).2,zero_mul]
  have he : z u * z u = 0 := hd Z hb hq hh u u
  exact (mul_eq_zero.mp he).elim id id

theorem pool_unique {M : Finset H} (hd : Detects M (pool M)) : UniquePivot M := by
  intro s t z w hz hw
  by_contra hne
  let Z := fun i j => (w t * w t * z i) * z j - (z s * z s * w i) * w j
  have hb : Block Z := by
    refine ⟨fun j => ?_,fun i => word_mul_sub hz.2.2.1 hw.2.2.1 _ _⟩
    convert word_mul_sub hz.2.2.1 hw.2.2.1 (w t * w t * z j) (z s * z s * w j) using 1
    funext i
    dsimp only [Z]
    ring
  have hq : Quiet M Z := by
    intro i hi j hj hij
    have hp {k : H} {u : H → ℂ} (hu : lone M k u) (a : ℂ) :
        a * u i * u j = 0 := by
      by_cases h : i = k
      · rw [hu.2.2.2 j hj (by rw [← h]; exact Ne.symm hij),mul_zero]
      · rw [hu.2.2.2 i hi h,mul_zero,zero_mul]
    exact sub_eq_zero.mpr ((hp hz _).trans (hp hw _).symm)
  have read {k : H} {u : H → ℂ} (hu : lone M k u) (a : ℂ) :
      ∑ i ∈ univ \ M, a * u i * u i = a * u k * u k := by
    rw [sum_eq_single_of_mem k (mem_sdiff.mpr ⟨mem_univ _,hu.1⟩)]
    intro i hi h
    rw [hu.2.2.2 i (mem_sdiff.mp hi).2 h,mul_zero]
  have he (i : H) (_ : i ∉ M) : pool M (fun j => Z j j) i = 0 := by
    simp only [pool,Z,sum_sub_distrib,read hz,read hw]
    ring
  have e := hd Z hb hq he s s
  simp only [Z,hw.2.2.2 s hz.1 hne,mul_zero,sub_zero] at e
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hw.2.1 hw.2.1) hz.2.1) hz.2.1 e

/-- No size cutoff. A single concrete test is equivalent to universal validity
of the square-profile criterion, and to a pair of scalar rank conditions. -/
theorem profile_all (M : Finset H) :
    ((∀ T, Homogeneous T → (Detects M T ↔ Sees M T)) ↔ Detects M (pool M)) ∧
    (Detects M (pool M) ↔ Separates M ∧ UniquePivot M) := by
  have both (hd : Detects M (pool M)) := And.intro (pool_separates hd) (pool_unique hd)
  exact ⟨⟨fun h => (h _ (pool_homogeneous M)).mpr (pool_sees M), fun hd _ hT =>
      profile_of_unique (both hd).2 (both hd).1 hT⟩,
    ⟨both, fun h => (profile_of_unique h.2 h.1 (pool_homogeneous M)).mpr (pool_sees M)⟩⟩

end AegisOmega.Transfer
