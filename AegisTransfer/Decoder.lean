/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Optimal

/-! Three-step interpolation. No step reads an erased entry. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

def depth (x : L) : ℕ :=
  if fstBit x = 0 then 3 else if sndBit x = 0 then 2 else 1

theorem depths_ok : ∀ x : L, 0 < depth x ∧ depth x ≤ 3 ∧
    ∀ y ∈ (above x).erase x, depth y < depth x := by decide

def intact (F : Finset H) (x : L) : Finset H :=
  univ.filter fun s =>
    s ∉ F ∧ mix (fstBit x) s ∉ F ∧ mix (sndBit x) s ∉ F ∧
      mix (mix (fstBit x) (sndBit x)) s ∉ F

theorem intact_live {F : Finset H} (hf : F.card ≤ 15) (x : L) :
    (intact F x).Nonempty := by
  obtain ⟨s,h⟩ := survivor F hf (fstBit x) (sndBit x)
  exact ⟨s,mem_filter.mpr ⟨mem_univ _,h⟩⟩

def startAt (F : Finset H) (hf : F.card ≤ 15) (x : L) :=
  (intact F x).min' (intact_live hf x)

theorem intact_start (F : Finset H) (hf : F.card ≤ 15) (x : L) :
    startAt F hf x ∈ intact F x := min'_mem _ _

def iterateRead (F : Finset H) (hf : F.card ≤ 15) (z : H → ℝ) : ℕ → L → ℝ
  | 0, _ => 0
  | n+1, x =>
    let s := startAt F hf x
    W s (thin x) * (squareRead x s z / 4 -
      ∑ y ∈ (above x).erase x, W s (thin y) * iterateRead F hf z n y)

def repair (F : Finset H) (hf : F.card ≤ 15) (z : H → ℝ) : L → ℝ :=
  iterateRead F hf z 3

theorem repair_congr {F : Finset H} (hf : F.card ≤ 15)
    {z z' : H → ℝ} (h : ∀ s ∉ F, z s = z' s) :
    repair F hf z = repair F hf z' := by
  have hiter (n : ℕ) : iterateRead F hf z n = iterateRead F hf z' n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      rw [iterateRead,iterateRead,ih]
      have hr : squareRead x (startAt F hf x) z = squareRead x (startAt F hf x) z' := by
        obtain ⟨h1,h2,h3,h4⟩ := (mem_filter.mp (intact_start F hf x)).2
        unfold squareRead
        dsimp only
        rw [h _ h1,h _ h2,h _ h3,h _ h4]
      dsimp only
      rw [hr]
  exact hiter 3

theorem local_error {F : Finset H} (hf : F.card ≤ 15) {v : L → ℝ} {δ : ℝ}
    {z : H → ℝ} (h : ∀ s ∉ F, |z s - band thin v s| ≤ δ) (x : L) :
    let s := startAt F hf x
    |squareRead x s z / 4 - ∑ y ∈ above x, W s (thin y) * v y| ≤ δ := by
  let s := startAt F hf x
  have hd : |squareRead x s (z - band thin v)| ≤ 4 * δ := by
    obtain ⟨hs,h1,h2,h3⟩ := (mem_filter.mp (intact_start F hf x)).2
    have hq (t) (ht : t ∉ F) : |(z-band thin v) t| ≤ δ := h t ht
    have ha (t) : |coeff t x| = 1 := bagua_abs _ _
    unfold squareRead
    dsimp only
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
    simp only [abs_mul,ha,one_mul]
    linarith [hq _ hs,hq _ h1,hq _ h2,hq _ h3]
  have hlin : squareRead x s (z - band thin v) =
      squareRead x s z - squareRead x s (band thin v) := by
    simp only [squareRead,Pi.sub_apply]
    ring
  rw [hlin,square_sum] at hd
  change |squareRead x s z / 4 - _| ≤ δ
  exact (abs_le.mpr (by
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    constructor <;> linarith))

theorem repair_bound {F : Finset H} (hf : F.card ≤ 15) {v : L → ℝ} {δ : ℝ}
    {z : H → ℝ} (h : ∀ s ∉ F, |z s - band thin v s| ≤ δ) (x : L) :
    |repair F hf z x - v x| ≤ fee x * δ := by
  have main (n : ℕ) (i : L) (hi : depth i ≤ n) :
      |iterateRead F hf z n i - v i| ≤ fee i * δ := by
    induction n generalizing i with
    | zero => exact False.elim ((not_lt.mpr hi) (depths_ok i).1)
    | succ n ih =>
      let s := startAt F hf i
      let w := W s (thin i)
      let N := (above i).erase i
      let old := fun j => W s (thin j) * v j
      let new := fun j => W s (thin j) * iterateRead F hf z n j
      have e : |(∑ j ∈ N, new j) - (∑ j ∈ N, old j)| ≤
          (↑(∑ j ∈ N, fee j) : ℝ) * δ := by
        rw [← sum_sub_distrib,Nat.cast_sum, Finset.sum_mul]
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
        simp only [new,old,← mul_sub,abs_mul,show |W s (thin j)| = 1 from bagua_abs _ _,one_mul]
        exact ih j (by have := (depths_ok i).2.2 j hj; omega)
      have ha : |w| = 1 := bagua_abs _ _
      have hw : w*w = 1 := by rw [← W_mix,mix_same,W_zero]
      have hdec : iterateRead F hf z (n+1) i - v i =
          w * ((squareRead i s z / 4 - ∑ j ∈ above i, old j) -
            ((∑ j ∈ N, new j) - ∑ j ∈ N, old j)) := by
        change w * (squareRead i s z / 4 - ∑ j ∈ N, new j) - v i = _
        rw [← sum_erase_add _ old (triangular i).1]
        change _ = w * ((squareRead i s z / 4 - ((∑ j ∈ N, old j) + w * v i)) - _)
        linear_combination v i * hw
      rw [hdec,abs_mul,ha,one_mul,← (triangular i).2,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact (abs_sub _ _).trans (add_le_add (local_error hf h i) e)
  exact main 3 x (depths_ok x).2.1

theorem repair_exact {F : Finset H} (hf : F.card ≤ 15) {v : L → ℝ} {z : H → ℝ}
    (h : ∀ s ∉ F, z s = band thin v s) : repair F hf z = v := by
  funext x
  have h0 : ∀ s ∉ F, |z s - band thin v s| ≤ 0 :=
    fun s hs => by rw [h s hs,sub_self,abs_zero]
  have ht := repair_bound hf h0 x
  rw [mul_zero] at ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)

end AegisOmega.Transfer
