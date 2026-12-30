/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Triangular

/-! Sharp worst-case erasure threshold for any choice of nineteen distinct
columns of the 64 by 64 real Walsh matrix. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 1050000
set_option maxRecDepth 12000

def lower (i : Fin 9) : L := (⟨i.val, by omega⟩ : Fin 19)
def upper (j : Fin 10) : L := (⟨j.val+9, by omega⟩ : Fin 19)

theorem split_labels :
    (∀ i k, lower i = lower k → i = k) ∧
    (∀ j l, upper j = upper l → j = l) ∧
    ∀ i j, lower i ≠ upper j := by decide

/-- Among the 90 cross-pairs two have the same binary difference. -/
theorem parallelogram {e : L → H} (he : Function.Injective e) :
    ∃ a b c d : L,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      mix (e a) (e b) = mix (e c) (e d) := by
  let f := fun p : Fin 9 × Fin 10 => mix (e (lower p.1)) (e (upper p.2))
  have hn : ¬ Function.Injective f := by
    intro hi
    have h := Fintype.card_le_of_injective _ hi
    norm_num [H] at h
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨⟨i,j⟩,⟨k,l⟩,h,hne⟩ := hn
  obtain ⟨h1,h2,h3⟩ := split_labels
  change mix (e (lower i)) (e (upper j)) = mix (e (lower k)) (e (upper l)) at h
  refine ⟨lower i,upper j,lower k,upper l,h3 _ _,?_,h3 _ _,Ne.symm (h3 _ _),?_,h3 _ _,h⟩
  · intro heq
    rw [heq] at h
    have h' := congrArg (mix (e (lower k))) h
    simp only [mix_cancel] at h'
    exact hne (Prod.ext (h1 i k heq) (h2 j l (he h')))
  · intro heq
    rw [heq, mix_comm _ (e (upper l)), mix_comm (e (lower k))] at h
    have h' := congrArg (mix (e (upper l))) h
    simp only [mix_cancel] at h'
    exact hne (Prod.ext (h1 i k (he h')) (h2 j l heq))

theorem sign_cases (s a : H) : W s a = 1 ∨ W s a = -1 := by
  unfold W AegisOmega.KernelMean.Packet.Dyadic.baguaValue
  split <;> simp

theorem square_values {a b c d : H} (h : mix a b = mix c d) (s : H) :
    let z := W s a + W s b + W s c + W s d
    W s a * z = if z ≠ 0 then 4 else 0 := by
  have h' := congrArg (W s) h
  rw [W_mix,W_mix] at h'
  dsimp only
  rcases sign_cases s a with ha|ha <;> rcases sign_cases s b with hb|hb <;>
    rcases sign_cases s c with hc|hc <;> rcases sign_cases s d with hd|hd <;>
    norm_num [ha,hb,hc,hd] at h' <;> norm_num [ha,hb,hc,hd]

def nonzeroMasks (z : H → ℝ) : Finset H := univ.filter fun s => z s ≠ 0

theorem inverse_general {e : L → H} (he : Function.Injective e) (v : L → ℝ) (x : L) :
    ∑ s, W s (e x) * band e v s = 64 * v x := by
  simp only [band, Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,W_gram,he.eq_iff]
  simp [ite_mul]

/-- A counterexample to any claim of recovery from every 16-mask deletion. -/
theorem obstruction_16 {e : L → H} (he : Function.Injective e) :
    ∃ v : L → ℝ, v ≠ 0 ∧ (nonzeroMasks (band e v)).card = 16 := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,h⟩ := parallelogram he
  let v : L → ℝ := fun x => if x ∈ ({a,b,c,d} : Finset L) then 1 else 0
  have hv : v a = 1 := by simp [v]
  have hne : v ≠ 0 := by
    intro het
    rw [het] at hv
    norm_num at hv
  have form (s : H) :
      band e v s = W s (e a) + W s (e b) + W s (e c) + W s (e d) := by
    have sn : (univ : Finset L).filter (fun x => x ∈ ({a,b,c,d} : Finset L)) = {a,b,c,d} := by
      ext; simp
    dsimp only [band,v]
    simp only [mul_ite,mul_one,mul_zero,← sum_filter,sn]
    simp [hab,hac,had,hbc,hbd,hcd,add_assoc]
  have hs (s : H) :
      W s (e a) * band e v s = if band e v s ≠ 0 then 4 else 0 := by
    rw [form]; exact square_values h s
  refine ⟨v,hne,?_⟩
  have hc := inverse_general he v a
  simp only [hs,hv,mul_one,← sum_filter,sum_const,nsmul_eq_mul] at hc
  have hcard : (↑(nonzeroMasks (band e v)).card:ℝ) * 4 = 64 := hc
  exact_mod_cast (show (↑(nonzeroMasks (band e v)).card:ℝ) = 16 by linarith)

/-- Exact minimax statement. An erasure set is known to the decoder. -/
def Survives (e : L → H) (k : ℕ) : Prop :=
  ∀ (F : Finset H), F.card ≤ k → ∀ v w : L → ℝ,
    (∀ s ∉ F, band e v s = band e w s) → v = w

theorem optimal_fifteen :
    Survives thin 15 ∧ ∀ e : L → H, Function.Injective e → ¬ Survives e 16 := by
  refine ⟨fun _ hf _ _ h => fifteen_erasures hf h,?_⟩
  intro e he hg
  obtain ⟨v,hv,hc⟩ := obstruction_16 he
  apply hv
  refine hg _ hc.le v 0 ?_
  intro s hs
  have hz : band e v s = 0 := by simpa [nonzeroMasks] using hs
  rw [hz]
  simp [band]

end AegisOmega.Transfer
