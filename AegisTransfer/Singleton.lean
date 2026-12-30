/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Support

/-! A single erasure pattern cannot expose two different singleton directions. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 900000

theorem lone_unique {M : Finset H} (hm : M.card ≤ 15) {s t : H} {z w : H → ℂ}
    (h : lone M s z) (g : lone M t w) : s = t := by
  classical
  by_contra hst
  obtain ⟨hc,hs⟩ := lone_signs hm h
  have ht := (lone_signs hm g).2
  let f (i : H) := decide (z i * w t = w i * z s)
  have hn : ¬ Set.InjOn f M := by
    intro hi
    have h' : (M.image f).card ≤ 2 := by
      simpa using card_le_univ (M.image f)
    rw [card_image_of_injOn hi,hc] at h'
    omega
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,heq,hab⟩ := hn
  change a ∈ M at ha
  change b ∈ M at hb
  have ha0 : w a ≠ 0 := by
    rcases ht a ha with hh|hh <;> simp [hh,g.2.1]
  have hm' : w a * z b - z a * w b = 0 := by
    rcases hs a ha with h1|h1 <;> rcases hs b hb with h2|h2 <;>
      rcases ht a ha with h3|h3 <;> rcases ht b hb with h4|h4 <;>
      simp only [f,h1,h2,h3,h4] at heq ⊢ <;>
      first | ring1 | (exfalso; simp [mul_comm, g.2.1,h.2.1,neg_eq_iff_add_eq_zero,
        eq_neg_iff_add_eq_zero,← two_mul] at heq)
  let F := insert s (insert t ((M.erase a).erase b))
  have hf : F.card ≤ 15 := by
    have hb' := mem_erase.mpr ⟨Ne.symm hab,hb⟩
    have hk := card_insert_le s (insert t ((M.erase a).erase b))
    have hq := card_insert_le t ((M.erase a).erase b)
    rw [card_erase_of_mem hb',card_erase_of_mem ha,hc] at hq
    unfold F
    omega
  have hz : ∀ r ∉ F, w a * z r - z a * w r = 0 := by
    intro r hr
    simp only [F,mem_insert,not_or] at hr
    by_cases hrb : r = b
    · rwa [hrb]
    by_cases hra : r = a
    · rw [hra]; ring
    have hu : r ∉ M := fun H => hr.2.2 (mem_erase.mpr ⟨hrb,mem_erase.mpr ⟨hra,H⟩⟩)
    rw [h.2.2.2 r hu hr.1,g.2.2.2 r hu hr.2.1]
    ring
  have h' := word_zero (word_mul_sub h.2.2.1 g.2.2.1 (w a) (z a)) hf hz s
  rw [g.2.2.2 s h.1 hst,mul_zero,sub_zero] at h'
  exact mul_ne_zero ha0 h.2.1 h'

end AegisOmega.Transfer
