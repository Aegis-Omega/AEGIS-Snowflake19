/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Vertices

/-! Two applications of the same pairing inequality give a second support bound.
Taking a difference across both endpoints reads just their common coefficient. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

namespace Stars

def loc (f : H → ℂ) : Finset H := univ.filter fun s => f s ≠ 0
theorem mem_loc {f : H → ℂ} {s : H} : s ∈ loc f ↔ f s ≠ 0 := by simp [loc]

theorem pairing (i : V) {S A B : Finset H}
    (ha : ∀ s ∈ A, s ∈ S ∨ flip i s ∈ S)
    (hb : ∀ s ∈ B, s ∈ S ∧ flip i s ∈ S) :
    A.card + B.card ≤ 2 * S.card := by
  let f : Finset H → H → ℕ := fun T s => if s ∈ T then 1 else 0
  have add (s : H) : f A s + f B s ≤ f S s + f S (flip i s) := by
    by_cases hs : s ∈ B
    · obtain ⟨hl,hr⟩ := hb s hs
      simp [f,hl,hr,hs]
      split <;> decide
    · by_cases ht : s ∈ A
      · rcases ha s ht with ht'|ht' <;> simp [f,hs,ht,ht']
      · simp [f,hs,ht]
  have tot (T : Finset H) : ∑ s, f T s = T.card := by
    dsimp only [f]
    rw [← sum_filter]
    simp
  have h := sum_le_sum (s:=univ) fun s _ => add s
  rwa [sum_add_distrib,sum_add_distrib,sum_flip i (f S),tot,tot,tot,← two_mul] at h

def jump (v : L → ℂ) (i : V) (s : H) := wave v s - wave v (flip i s)

theorem cross_eq (i : V) (x : L) :
    (W (bit i) (thin x):ℂ) = if crosses i x then -1 else 1 := by
  unfold crosses
  rcases sign_cases (bit i) (thin x) with hs|hs
  · have h : wint (bit i) (thin x) = 1 := by exact_mod_cast (wint_real _ _).trans hs
    simp [hs,h]
  · have h : wint (bit i) (thin x) = -1 := by exact_mod_cast (wint_real _ _).trans hs
    simp [hs,h]

theorem jump_eq (v : L → ℂ) (i : V) (s : H) :
    jump v i s = ∑ x : L, if crosses i x then 2 * (W s (thin x):ℂ) * v x else 0 := by
  rw [jump,wave,wave,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [flip,mix_W,Complex.ofReal_mul,cross_eq]
  split <;> ring

theorem read_edge {i : V} {x : L} (hx : crosses i x) :
    ∃ j, ∀ (v : L → ℂ) (s : H),
      jump v i s - jump v i (flip j s) = 4 * (W s (thin x):ℂ) * v x := by
  obtain ⟨j,hij,_,hj⟩ := star_data i x hx
  have eq (y : L) (hy : crosses i y) (hyj : crosses j y) : y = x := by
    obtain ⟨k,_,hk,h⟩ := star_data i y hy
    have he := ((h j).mp hyj).resolve_left hij.symm
    subst k
    obtain ⟨l,_,hl,hh⟩ := star_data i x hx
    have h' := ((hh j).mp ((hj j).mpr (.inr rfl))).resolve_left hij.symm
    subst l
    exact hk.symm.trans hl
  refine ⟨j,fun v s => ?_⟩
  rw [jump_eq,jump_eq,← sum_sub_distrib,sum_eq_single_of_mem x (mem_univ _)]
  · simp only [hx,ite_true,flip,mix_W,Complex.ofReal_mul,cross_eq,(hj j).mpr (.inr rfl)]
    ring
  · intro y _ hne
    by_cases hi : crosses i y
    · have h : ¬crosses j y := fun hy => hne (eq y hi hy)
      simp [hi,flip,mix_W,cross_eq,h]
    · simp [hi]

theorem dispersed {v : L → ℂ} {i : V} {x : L} (hi : crosses i x) (hx : v x ≠ 0) :
    ∃ j, (∀ s, jump v i s ≠ jump v i (flip j s)) ∧
      ∀ w : L → ℂ, w x = 0 → ∀ s, jump w i s = jump w i (flip j s) := by
  obtain ⟨j,hj⟩ := read_edge hi
  refine ⟨j,fun s => sub_ne_zero.mp ?_,fun w hw s => sub_eq_zero.mp ?_⟩
  · rw [hj]
    rcases sign_cases s (thin x) with h|h <;> simp [h,hx]
  · rw [hj,hw,mul_zero]

theorem large_jump {v : L → ℂ} {i : V} {x : L} (hi : crosses i x) (hx : v x ≠ 0) :
    32 ≤ (loc (jump v i)).card := by
  obtain ⟨j,hj,_⟩ := dispersed hi hx
  have h := pairing j (S:=loc (jump v i)) (A:=univ) (B:=∅) (fun s _ => by
    by_cases hs : jump v i s = 0
    · exact Or.inr (mem_loc.mpr fun e => hj s (hs.trans e.symm))
    · exact Or.inl (mem_loc.mpr hs)) (by simp)
  have h64 : (univ : Finset H).card = 64 := by simp [H]
  omega

theorem jump_pair {S : Finset H} {v : L → ℂ} (h : ∀ s ∉ S, wave v s = 0)
    (i : V) (s : H) (hs : s ∈ loc (jump v i)) : s ∈ S ∨ flip i s ∈ S := by
  by_contra! hn
  exact mem_loc.mp hs (by rw [jump,h s hn.1,h _ hn.2, sub_self])

end Stars
end AegisOmega.Transfer
