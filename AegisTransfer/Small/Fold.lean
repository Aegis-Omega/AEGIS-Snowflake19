/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
See LICENSE and NOTICE for the source attributions.
-/
module

public import AegisTransfer.Small.Slice

/-! Every nonzero word of weight at most 23 vanishes on one complete sign half. -/
@[expose] public section
noncomputable section

namespace AegisOmega.Transfer.Small
open Finset Stars
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

theorem other_half {p : Dir} (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (univ.filter fun u => wint u (axis p) = b).card = 32 := by
  rcases hb with rfl|rfl
  · exact half32 p
  have eq : (univ.filter fun u => wint u (axis p) = -1) =
      univ \ (univ.filter fun u => wint u (axis p) = 1) := by
    ext s
    rcases wint_cases s (axis p) with he|he <;> simp [he]
  rw [eq,card_sdiff_of_subset (subset_univ _),half32]
  simp [H]

theorem jump_vanish {n : L → ℤ} {p : Dir} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (h : count (gateHalf p b (zband n)) ≤ 7) {i j : V} (hij : i ≠ j)
    (hi : wint (bit i) (axis p) = 1) (hj : wint (bit j) (axis p) = 1)
    (s : H) : jump j (jump i (gateHalf p b (zband n))) s = 0 := by
  have hc := jump_bound j (jump i (gateHalf p b (zband n)))
  have ht := jump_bound i (gateHalf p b (zband n))
  have small : count (jump j (jump i (gateHalf p b (zband n)))) < 32 := by omega
  clear hc ht
  rw [jump_half _ _ _ _ hi,jump_half _ _ _ _ hj] at small ⊢
  change count (gateHalf p b (jump j (diff n i))) < 32 at small
  change gateHalf p b (jump j (diff n i)) s = 0
  by_cases hd : Disjoint (Stars.active n i) (Stars.active n j)
  · simp [gateHalf,jump,no_common hd]
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hd
  obtain ⟨k,_,hk,hk'⟩ := isolate hx
  have hjk := ((hk j).mp (Stars.mem_active.mp hx').1).resolve_left hij.symm
  subst k
  have hx2 : count (gateHalf p b (jump j (diff n i))) = 32 := by
    rw [count_support,← other_half (p:=p) b hb]
    congr 1
    ext u
    have he : jump j (diff n i) u = 2 * term n x u := by
      rw [jump,single_flip hx hk']
      ring
    rw [mem_filter,mem_filter]
    simp only [mem_univ,true_and,gateHalf]
    by_cases hu : wint u (axis p) = b
    · rw [ite_eq_left hu,he]
      exact iff_of_true (term_nonzero hx u) hu
    · simp [hu]
  omega

/-- The minimum weight of the restriction to any pair half is at least eight. -/
theorem vanish {n : L → ℤ} {p : Dir} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (h : count (gateHalf p b (zband n)) ≤ 7) (s : H) :
    gateHalf p b (zband n) s = 0 := by
  let f := gateHalf p b (zband n)
  have hz (i : V) (hi : wint (bit i) (axis p) = 1) (u : H) : jump i f u = 0 := by
    refine rigid (p:=p) ((jump_bound i f).trans_lt (show 2 * count f < 32 by unfold f;omega)) ?_ u
    intro j hj v
    by_cases he : i = j
    · subst j
      rw [show jump i f (Stars.flip i v) = -jump i f v by
        unfold jump;rw [twice];ring, live_neg]
    · exact congrArg live (sub_eq_zero.mp (jump_vanish hb h he hi hj v)).symm
  exact rigid (p:=p) (show count f < 32 by unfold f;omega)
    (fun i hi v => congrArg live (sub_eq_zero.mp (hz i hi v)).symm) s

theorem select_axis {n : L → ℤ} (h : count (zband n) ≤ 23)
    (hne : ∃ s, zband n s ≠ 0) :
    ∃ (p : Dir) (e : ℤ), (e = 1 ∨ e = -1) ∧
      ∀ s, diff n (Classical.choose (small_star h hne)) s = 0 ↔ wint s (axis p) = -e := by
  let i := Classical.choose (small_star h hne)
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (Classical.choose_spec (small_star h hne))
  have hx : x ∈ Stars.active n i := by simp [i,he]
  have hy : y ∈ Stars.active n i := by simp [i,he]
  obtain ⟨p,hp⟩ := axis_of_edge i x y hxy (Stars.mem_active.mp hx).1 (Stars.mem_active.mp hy).1
  obtain ⟨u,hu⟩ := eq_zero_at h i
  have hd (s : H) : diff n i s = 2 * wint s (thin x) * n x + 2 * wint s (thin y) * n y := by
    rw [diff_sum,show Stars.active n i = {x,y} from he,sum_pair hxy]
    rfl
  have hk : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ n y = e * n x := by
    rw [hd] at hu
    rcases wint_cases u (thin x) with ha|ha <;>
      rcases wint_cases u (thin y) with hb|hb <;> simp [ha,hb] at hu
    all_goals first | exact ⟨1,Or.inl rfl,by omega⟩ | exact ⟨-1,Or.inr rfl,by omega⟩
  obtain ⟨e,he',hen⟩ := hk
  refine ⟨p,e,he',fun s => ?_⟩
  have hn := (Stars.mem_active.mp hx).2
  rw [hp,wint_right,hd,hen]
  rcases he' with rfl|rfl <;> rcases wint_cases s (thin x) with ha|ha <;>
    rcases wint_cases s (thin y) with hb|hb <;> simp [ha,hb] <;> omega

theorem folded {n : L → ℤ} (h : count (zband n) ≤ 23)
    (hne : ∃ s, zband n s ≠ 0) :
    ∃ (p : Dir) (e : ℤ), (e = 1 ∨ e = -1) ∧ ∀ s, wint s (axis p) ≠ e → zband n s = 0 := by
  let i := Classical.choose (small_star h hne)
  obtain ⟨p,e,he,hp⟩ := select_axis h hne
  have hb : -e = 1 ∨ -e = -1 := by omega
  let g := gateHalf p (-e) (zband n)
  have hk (s : H) : (if wint s (axis p) = e then 1 else 0 : ℕ) + 2 * live (g s) ≤
      live (zband n s) + live (zband n (Stars.flip i s)) := by
    have a := hp s
    change zband n s - zband n (Stars.flip i s) = 0 ↔ _ at a
    have hw := wint_cases s (axis p)
    unfold g gateHalf live
    split_ifs <;> omega
  have hw := sum_le_sum (s:=univ) fun s _ => hk s
  rw [sum_add_distrib,sum_add_distrib,← card_filter,other_half e he,← mul_sum,
      sum_flip i (fun u => live (zband n u))] at hw
  have hg : count g ≤ 7 := by unfold count at *;omega
  refine ⟨p,e,he,fun s hs => ?_⟩
  have hh : wint s (axis p) = -e := by
    have := wint_cases s (axis p)
    omega
  simpa [gateHalf,hh] using vanish hb hg s

end AegisOmega.Transfer.Small
