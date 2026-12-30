/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Twenty
public import AegisTransfer.Patterns.Pooling

/-! The uniform 21-erasure guarantee is sharp for the full homogeneous class.
Two square profiles can cancel when only their visible sum is recorded. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 400000
set_option maxRecDepth 22000

def twentyTwo : Finset H :=
  {0,8,10,12,16,18,20,24,26,28,32,34,36,40,42,44,48,50,52,56,58,60}

/-- The two polynomials are (1+X₀)(1+X₁) and (1+X₀)(1+X₂). -/
def firstPair : Finset L := {0,5,3,8}
def secondPair : Finset L := {0,5,17,9}

theorem two_pairs : twentyTwo.card = 22 ∧ 4 ∉ twentyTwo ∧ 2 ∉ twentyTwo ∧
    (∀ r : H, r ∉ twentyTwo → (zband (binaryWord firstPair) r ≠ 0 ↔ r = 4)) ∧
    (∀ r : H, r ∉ twentyTwo → (zband (binaryWord secondPair) r ≠ 0 ↔ r = 2)) := by decide

theorem lone_pair {p : H} {A : Finset L} (hp : p ∉ twentyTwo)
    (ha : ∀ r : H, r ∉ twentyTwo → (zband (binaryWord A) r ≠ 0 ↔ r = p)) :
    lone twentyTwo p (fun s => (zband (binaryWord A) s : ℂ)) := by
  refine ⟨hp,?_,int_word _,fun r hr hr' => ?_⟩
  · dsimp only
    exact_mod_cast (ha p hp).mpr rfl
  · have h : zband (binaryWord A) r = 0 :=
      Classical.byContradiction fun e => hr' ((ha r hr).mp e)
    dsimp only
    rw [h,Int.cast_zero]

theorem lone_separates {M : Finset H} (hm : M.card ≤ 22) {p : H} {z : H → ℂ}
    (hz : lone M p z) : Separates M := by
  intro w hw hw' s
  have hc : (insert p M).card ≤ 23 := by rw [card_insert_of_notMem hz.1];omega
  have h := proportional23 hc hz.2.2.1 hw
    (fun t ht => by simp only [mem_insert,not_or] at ht; exact hz.2.2.2 t ht.2 ht.1)
    (fun t ht => hw' t (fun e => ht (mem_insert_of_mem e))) p s
  rw [hw' p hz.1,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hz.2.1

theorem boundary22 : twentyTwo.card = 22 ∧ Separates twentyTwo ∧ ¬UniquePivot twentyTwo ∧
    Homogeneous (pool twentyTwo) ∧ Sees twentyTwo (pool twentyTwo) ∧
    ¬Detects twentyTwo (pool twentyTwo) := by
  obtain ⟨hc,hp,hq,ha,hb⟩ := two_pairs
  have la := lone_pair hp ha
  have lb := lone_pair hq hb
  have hu : ¬ UniquePivot twentyTwo := fun h => absurd (h la lb) (by decide)
  exact ⟨hc,lone_separates hc.le la,hu,pool_homogeneous _,pool_sees _,
    fun h => hu (pool_unique h)⟩

end AegisOmega.Transfer
