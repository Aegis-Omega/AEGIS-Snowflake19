/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Width

/-! Matching witnesses for each of the first four generalized support sizes. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000


/-- Four words (1+X₀)(1+Xᵢ) for i = 1, 2, 4, 5. -/
def spokes (i : H) : Finset L :=
  if i = 52 then firstPair else
  if i = 50 then secondPair else
  if i = 38 then {0,5,16,6} else {0,5,2,7}

def ports (k : Fin 5) : Finset H :=
  if k = 0 then ∅ else
  if k = 1 then {52} else
  if k = 2 then {52,50} else
  if k = 3 then {52,50,38} else {52,50,38,22}

def hitSet (k : Fin 5) :=
  univ.filter fun s : H => ∃ i ∈ ports k, zband (binaryWord (spokes i)) s ≠ 0

theorem ports_size : ∀ k : Fin 5, (ports k).card = k.val ∧
    2^k.val * (32 - (hitSet k).card) = 32 ∧
    ∀ i ∈ ports k, ∀ j ∈ ports k, (zband (binaryWord (spokes i)) j ≠ 0 ↔ j = i) := by
  intro k;fin_cases k <;> as_aux_lemma => decide

theorem attained (k : ℕ) (hk : k ≤ 4) :
    ∃ P S : Finset H, P.card = k ∧ 2^k * (32 - S.card) = 32 ∧ freeOn P S := by
  let j : Fin 5 := ⟨k,by omega⟩
  obtain ⟨ha,hb,hc⟩ := ports_size j
  refine ⟨ports j,hitSet j,ha,hb,?_⟩
  intro i hi
  let n := binaryWord (spokes i)
  refine ⟨_,int_word n,?_,?_,?_⟩
  · intro s hs
    have h : zband n s = 0 :=
      not_ne_iff.mp fun e => hs (mem_filter.mpr ⟨mem_univ _,i,hi,e⟩)
    simp [h]
  · have h : zband n i ≠ 0 := (hc i hi i hi).mpr rfl
    exact_mod_cast h
  · intro u hu hne
    have h : zband n u = 0 := not_ne_iff.mp (mt (hc i hi u hu).mp hne)
    simp [h]

end AegisOmega.Transfer.Small
