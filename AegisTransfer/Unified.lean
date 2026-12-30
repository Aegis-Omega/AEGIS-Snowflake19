/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Window
public import AegisTransfer.Decoder

/-! Two independent kinds of deletion. Prime deletions occur before the
arithmetic weights are fixed. Walsh erasures may be chosen afterwards. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Filter AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 1300000

def switched (S : Finset ℕ) (a : Weights) (r : ℕ) (p : Pick r) (s : H) : ℝ :=
  64 * bary S a (fun d => baguaAverage (actualRead baguaLevel r p d)) (wireT s) / radius r

theorem scale_signal (r : ℕ) (v : L → ℝ) (s : H) :
    64 * baguaAverage (pack (linked (fun i => radius r * v i))) (wireT s) =
      radius r * band thin v s := by
  rw [switch_exact, band, band, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Noise bound with an explicit decoder using only surviving terms. -/
def Protected (ε δ : ℝ) (r U : ℕ) (T : Finset ℕ) : Prop :=
  ∀ F : Finset ℕ, (F.card : ℝ) ≤ (49/100) * (fullWindow ε U).card →
  ∀ (p₀ : Pick r) (v : L → ℝ), (∀ x, |v x| ≤ 1) →
  ∃ a, legal (T \ F) (witnessCount ε U - F.card) a ∧
    switched (T \ F) a r p₀ = band thin v ∧
    (∀ (p : Pick r) (s : H), |switched (T \ F) a r p s - band thin v s| ≤ δ) ∧
    ∀ (M : Finset H) (hm : M.card ≤ 15),
      (∀ z, (∀ s ∉ M, z s = switched (T \ F) a r p₀ s) → repair M hm z = v) ∧
      ∀ (p : Pick r) (z : H → ℝ) (σ : ℝ),
        (∀ s ∉ M, |z s - switched (T \ F) a r p s| ≤ σ) →
        ∀ x, |repair M hm z x - v x| ≤ fee x * (σ + δ)

theorem protected_of_fixed {ε δ : ℝ} {r U : ℕ} {T : Finset ℕ}
    (hr : 1 < r) (h : FixedAverages ε (((δ/16)/14200000)/2) r U T) :
    Protected ε δ r U T := by
  intro F hF p₀ v hv
  let g := fun i => radius r * v i
  have hg (i : L) : |g i| ≤ radius r := by
    rw [show g i = radius r * v i from rfl,abs_mul,abs_of_pos (radius_pos hr)]
    exact mul_le_of_le_one_right (radius_pos hr).le (hv _)
  obtain ⟨a,hc,hs,hm,_,hw,hp⟩ :=
    h F (erase_iff.mpr hF) p₀ (pack (linked g)) (pack_bounded (linked_fits hg))
  have he : switched (T \ F) a r p₀ = band thin v := by
    funext s
    rw [switched, hw, scale_signal, mul_div_cancel_left₀ _ (radius_pos hr).ne']
  have ht (p : Pick r) (s : H) :
      |switched (T \ F) a r p s - band thin v s| ≤ δ := by
    let Z := bary (T \ F) a (fun d => baguaAverage (actualRead baguaLevel r p d))
    let Y := baguaAverage (pack (linked g))
    have hy : band thin v s = 64 * Y (wireT s) / radius r := by
      exact ((div_eq_iff (radius_pos hr).ne').mpr
        ((scale_signal r v s).trans (mul_comm _ _))).symm
    have hz : |Z (wireT s) - Y (wireT s)| ≤ (((δ/16)/14200000)/2) * meshScale 1 (r^4) :=
      (hp p).2 _
    rw [hy, switched, ← sub_div, ← mul_sub, abs_div, abs_of_pos (radius_pos hr), abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 64), div_le_iff₀ (radius_pos hr)]
    exact (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 64)).trans
      (le_of_eq (by rw [radius]; ring))
  refine ⟨a,⟨hc,hs,hm⟩,he,ht,?_⟩
  intro M hm
  constructor
  · intro z hz
    rw [he] at hz
    exact repair_exact hm hz
  · intro p z σ hσ x
    refine repair_bound hm ?_ x
    intro s hM
    exact (abs_sub_le _ (switched (T \ F) a r p s) _).trans (add_le_add (hσ s hM) (ht p s))

/-- Unknown corrupted readings cost two known erasures per position.
Both the erasure set and the two hypothetical error sets can be arbitrary. -/
theorem corrupted {v w : L → ℝ} {M A B : Finset H} {z : H → ℝ} {δ η : ℝ}
    (hk : M.card + A.card + B.card ≤ 15)
    (hv : ∀ s ∉ M ∪ A, |z s - band thin v s| ≤ δ)
    (hw : ∀ s ∉ M ∪ B, |z s - band thin w s| ≤ η)
    (x : L) : |v x - w x| ≤ fee x * (δ + η) := by
  have hm : (M ∪ A ∪ B).card ≤ 15 :=
    (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le M A) _).trans hk)
  refine triangular_bound (v := v-w) hm ?_ x
  intro s hs
  simp only [mem_union,not_or] at hs
  rw [band_sub]
  refine (abs_sub_le _ (z s) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact hv s (by simp [hs.1.1,hs.1.2])
  · exact hw s (by simp [hs.1.1,hs.2])

/-- Joint result on a single prime set. The quantifiers over weights live
inside each task. A law is not required to encode unrelated data simultaneously. -/
theorem unified.{v} {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ U : ℕ in atTop,
      ∃ T : Finset ℕ, T ⊆ fullWindow ε U ∧
        (49/100 : ℝ) * (fullWindow ε U).card < (T.card:ℝ) ∧
        (∀ d ∈ T, d.Prime ∧ U < d ∧ (d:ℝ) ≤ (U:ℝ)^(2+ε) ∧ d % 18480 = 9239) ∧
        Protected ε δ r U T ∧ TwoPictures ε ((δ/16)/14200000) r U T ∧
        ∀ (D : Type v) [Fintype D] [DecidableEq D], Realizes D ε (δ/16) r U T := by
  filter_upwards [prime_tensors.{v} he (show 0 < δ/16 by positivity), eventually_ge_atTop 2]
    with r hr hr2
  filter_upwards [hr] with U hU
  obtain ⟨T,hT,hc,hp,hw,hi,hq⟩ := hU
  exact ⟨T,hT,hc,hp,protected_of_fixed (by omega) hw,hi,hq⟩

end AegisOmega.Transfer
