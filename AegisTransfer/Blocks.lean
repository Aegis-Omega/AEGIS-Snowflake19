/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Singleton

/-! A two-sided data lemma. If a punctured matrix of Walsh words is diagonal
and has a nonzero surviving diagonal entry then all missing diagonal entries
have that very same value. No Hermitian or positivity assumption is used. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset
set_option maxHeartbeats 950000

def Block (Z : H → H → ℂ) :=
  (∀ t, Word (fun s => Z s t)) ∧ (∀ s, Word (Z s))

def Quiet (M : Finset H) (Z : H → H → ℂ) :=
  ∀ s ∉ M, ∀ t ∉ M, s ≠ t → Z s t = 0

theorem source_block {D : Type*} [Fintype D] [DecidableEq D]
    (ρ : Matrix (L × D) (L × D) ℂ) (i j : D) :
    Block (fun s t => encodeJoint thin ∅ ρ (s,i) (t,j)) := by
  constructor
  · intro t
    refine ⟨fun x => ∑ y, (W t (thin y):ℂ) * ρ (x,i) (y,j) / 64,?_⟩
    funext s
    dsimp only
    rw [frame_formula,wave]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  · intro s
    refine ⟨fun y => ∑ x, (W s (thin x):ℂ) * ρ (x,i) (y,j) / 64,?_⟩
    funext t
    dsimp only
    rw [frame_formula,sum_comm,wave]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem word_eq {M : Finset H} (hm : M.card ≤ 15) {z w : H → ℂ}
    (hz : Word z) (hw : Word w) (h : ∀ i ∉ M, z i = w i) : ∀ i, z i = w i := by
  have he := word_zero (word_mul_sub hz hw 1 1) hm (fun i hi => by rw [h i hi,sub_self])
  simpa [sub_eq_zero] using he

theorem only_one_diagonal {M : Finset H} (hm : M.card ≤ 15) {Z : H → H → ℂ}
    (hb : Block Z) (hq : Quiet M Z) {s : H} (hs : s ∉ M) (hne : Z s s ≠ 0)
    (t : H) (ht : t ∉ M) (hnt : t ≠ s) : ∀ x, Z x t = 0 := by
  have hd : Z t t = 0 := by
    by_contra h'
    apply hnt
    exact lone_unique hm (z := fun i => Z i t) (w := fun i => Z i s)
      ⟨ht,h',hb.1 t,fun i hi h => hq i hi t ht h⟩
      ⟨hs,hne,hb.1 s,fun i hi h => hq i hi s hs h⟩
  apply word_zero (hb.1 t) hm
  intro i hi
  by_cases h : i = t
  · rwa [h]
  · exact hq i hi t ht h

theorem forced_diagonal {M : Finset H} (hm : M.card ≤ 15) {Z : H → H → ℂ}
    (hb : Block Z) (hq : Quiet M Z) {s : H} (hs : s ∉ M) (hne : Z s s ≠ 0) :
    ∀ f, Z f f = if f ∈ insert s M then Z s s else 0 := by
  have eq (f : H) : Z f s = Z s f := by
    refine word_eq hm (hb.1 s) (hb.2 s) ?_ f
    intro i hi
    by_cases h : i = s
    · rw [h]
    · rw [hq i hi s hs h,hq s hs i hi (Ne.symm h)]
  have ls : lone M s (Z s) := ⟨hs,hne,hb.2 s,fun i hi h => hq s hs i hi (Ne.symm h)⟩
  intro f
  by_cases hf : f ∈ M
  · rw [ite_eq_left (mem_insert_of_mem hf)]
    have hmul : Z s s * Z f f = Z f s * Z s f := by
      apply sub_eq_zero.mp
      refine word_zero (word_mul_sub (hb.2 f) (hb.2 s) (Z s s) (Z f s)) hm ?_ f
      intro t ht
      by_cases h : t = s
      · rw [h]; ring
      · rw [only_one_diagonal hm hb hq hs hne t ht h f,hq s hs t ht (Ne.symm h)]
        ring
    apply mul_left_cancel₀ hne
    rw [hmul, eq f]
    rcases (lone_signs hm ls).2 f hf with h|h
    · rw [h]
    · rw [h,neg_mul_neg]
  · by_cases he : f = s
    · subst f; simp
    · rw [only_one_diagonal hm hb hq hs hne f hf he f]
      simp [hf,he]

end AegisOmega.Transfer
