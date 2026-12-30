/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Stars

/-! If three terms survive on a star, at least five of each eight translated
values of its difference are nonzero. A word on 19 sites cannot pay for 40. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 720000
set_option maxRecDepth 22000

namespace Stars

def live (a : ℤ) : ℕ := if a = 0 then 0 else 1

def count (f : H → ℤ) := ∑ s, live (f s)

theorem count_support (f : H → ℤ) :
    count f = (univ.filter fun s => f s ≠ 0).card := by
  rw [card_filter]
  simp only [count,live,ne_eq,ite_not]

theorem live_edge (a b : ℤ) (hb : b ≠ 0) :
    1 ≤ live a + live (a-b) ∧ (live a + live (a-b) = 1 → a = 0 ∨ a = b) := by
  unfold live
  split <;> split <;> omega

theorem octant (d a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    5 ≤ (live d + live (d-a)) + (live (d-b) + live (d-b-a)) +
        (live (d-c) + live (d-c-a)) + (live (d-c-b) + live (d-c-b-a)) := by
  have h₀ := live_edge d a ha
  have h₁ := live_edge (d-b) a ha
  have h₂ := live_edge (d-c) a ha
  have h₃ := live_edge (d-c-b) a ha
  by_contra! h
  have e₀ := h₀.2 (by omega)
  have e₁ := h₁.2 (by omega)
  have e₂ := h₂.2 (by omega)
  have e₃ := h₃.2 (by omega)
  omega

theorem live_diff (a b : ℤ) : live (a-b) ≤ live a + live b := by
  unfold live
  split <;> split <;> split <;> omega

theorem diff_size (n : L → ℤ) (i : V) :
    count (diff n i) ≤ 2 * count (zband n) := by
  have h := sum_le_sum (s:=univ) fun s _ => live_diff (zband n s) (zband n (flip i s))
  rw [sum_add_distrib,sum_flip i (fun u => live (zband n u))] at h
  simpa [count,diff,two_mul] using h

theorem term_nonzero {n : L → ℤ} {i : V} {x : L} (hx : x ∈ active n i) (s : H) :
    2 * term n x s ≠ 0 := by
  have hn := (mem_active.mp hx).2
  rcases wint_cases s (thin x) with h|h <;> simp [term,h,hn]

theorem three_terms {n : L → ℤ} {i : V} {x y z : L} (hx : x ∈ active n i)
    (hy : y ∈ active n i) (hz : z ∈ active n i) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : 40 ≤ count (diff n i) := by
  obtain ⟨j,_,_,hj⟩ := isolate hx
  obtain ⟨k,_,_,hk⟩ := isolate hy
  obtain ⟨l,_,_,hl⟩ := isolate hz
  let N := fun s => live (diff n i s)
  let P := fun s => N s + N (flip j s)
  let Q := fun s => P s + P (flip k s)
  have hb (s : H) : 5 ≤ Q s + Q (flip l s) := by
    dsimp only [Q,P,N]
    simp only [single_flip hx hj,single_flip hy hk,single_flip hz hl]
    rw [term_flip n x k,ite_eq_right (fun h => hxy ((hk x hx).mp h).symm),
        term_flip n y l,ite_eq_right (fun h => hyz ((hl y hy).mp h).symm),
        term_flip n x k,ite_eq_right (fun h => hxy ((hk x hx).mp h).symm),
        term_flip n x l,ite_eq_right (fun h => hxz ((hl x hx).mp h).symm)]
    rw [← Nat.add_assoc]
    exact octant (diff n i s) (2 * term n x s) (2 * term n y s) (2 * term n z s) (term_nonzero hx s) (term_nonzero hy s) (term_nonzero hz s)
  have ht := sum_le_sum (s:=univ) fun s _ => hb s
  have eq (a : V) (f : H → ℕ) : ∑ s, (f s + f (flip a s)) = 2 * ∑ s, f s := by
    rw [sum_add_distrib,sum_flip,two_mul]
  rw [eq l Q,eq k P,eq j N] at ht
  have hs : (∑ _ : H, 5 : ℕ) = 320 := by simp [H]
  rw [hs] at ht
  change 320 ≤ 2 * (2 * (2 * count (diff n i))) at ht
  omega

theorem at_most_two {n : L → ℤ} (h : count (zband n) ≤ 19) (i : V) :
    (active n i).card ≤ 2 := by
  by_contra! hn
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  have := (three_terms hx hy hz hxy hxz hyz).trans (diff_size n i)
  omega

end Stars
end AegisOmega.Transfer
