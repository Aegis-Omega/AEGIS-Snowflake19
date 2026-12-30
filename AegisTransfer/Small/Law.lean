/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Physical

/-! Closed form for the actual loss count, indexed by the number of retained sensors. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


theorem first_range (k : ℕ) (hk : k ≤ 3) :
    (failures (16+k)).card =
      284 * Nat.choose 48 (64-(16+k)) + 912 * Nat.choose 44 (64-(16+k)) := by
  rw [failure_count hk,show 64-(16+k) = 48-k by omega,Nat.choose_symm (by omega : k ≤ 48),
    Nat.choose_eq_zero_of_lt (by omega : 44 < 48-k),mul_zero,add_zero]

theorem second_range (k : ℕ) (hk : k ≤ 3) :
    (failures (20+k)).card =
      284 * Nat.choose 48 (64-(20+k)) + 912 * Nat.choose 44 (64-(20+k)) := by
  rw [all_counts k hk,show 64-(20+k) = 48-(4+k) by omega,
    Nat.choose_symm (by omega : 4+k ≤ 48),show 48-(4+k) = 44-k by omega,
    Nat.choose_symm (by omega : k ≤ 44)]

theorem loss_law (k : ℕ) (hk : k ≤ 23) :
    (failures k).card = 284 * Nat.choose 48 (64-k) + 912 * Nat.choose 44 (64-k) := by
  by_cases h : k ≤ 15
  · have h0 : failures k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro M hm
      obtain ⟨he,hn⟩ := (mem_failures k M).mp hm
      exact hn (small_separates (by omega))
    rw [h0,card_empty,Nat.choose_eq_zero_of_lt (by omega : 48 < 64-k),
      Nat.choose_eq_zero_of_lt (by omega : 44 < 64-k),mul_zero,mul_zero,add_zero]
  by_cases h2 : k ≤ 19
  · simpa only [show 16+(k-16) = k by omega] using first_range (k-16) (by omega)
  simpa only [show 20+(k-20) = k by omega] using second_range (k-20) (by omega)

open scoped Classical in
theorem same_masks (k : ℕ) (hk : k ≤ 25) (b : Bool) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    (powersetCard k univ).filter (fun M => Collision thin b M c) = failures k := by
  ext M
  rw [mem_filter,mem_failures,mem_powersetCard]
  constructor
  · rintro ⟨⟨_,h⟩,hn⟩
    exact ⟨h,(collision25 (h.le.trans hk) hc hc1 b).mp hn⟩
  · rintro ⟨h,hn⟩
    exact ⟨⟨subset_univ _,h⟩,(collision25 (h.le.trans hk) hc hc1 b).mpr hn⟩

end AegisOmega.Transfer.Small
