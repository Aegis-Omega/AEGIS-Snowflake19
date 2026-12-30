/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Walsh
public import AegisRobust.Forms

/-! A single prime law carries two independent real functions on the original
nineteen cells. The admissible set of pairs is a diamond at each cell. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open AegisOmega.KernelMean.Packet.Dyadic CleanRH.Snowflake19 Finset
open scoped Classical
set_option maxHeartbeats 800000

def pad (u : L → ℝ) : H → ℝ := Function.extend encode u (fun _ => 0)

@[simp] theorem pad_encode (u : L → ℝ) (x : L) : pad u (encode x) = u x :=
  encode_injective.extend_apply u _ x

theorem pad_other (u : L → ℝ) (i : H) (h : ¬∃ x, encode x = i) :
    pad u i = 0 := Function.extend_apply' u _ i h

theorem complement_out (x : L) : ¬∃ y, encode y = mix 63 (encode x) := by
  rintro ⟨y,hy⟩
  apply no_complements y x
  rw [hy,mix_assoc,mix_same,mix_zero]

abbrev Pictures := Bool → Cell → ℝ

def Diamond (u : Pictures) (B : ℝ) : Prop := ∀ p, |u false p| + |u true p| ≤ 2 * B

def halfPair (u : Pictures) (b : Bool) (x : L) : ℝ :=
  (u false (encoding.symm x) + sign b * u true (encoding.symm x)) / 2

def pack (u : Pictures) (i : H) : ℝ :=
  pad (halfPair u false) i + pad (halfPair u true) (mix 63 i)

theorem pack_left (u : Pictures) (x : L) :
    pack u (encode x) = halfPair u false x := by
  rw [pack, pad_encode, pad_other _ _ (complement_out x), add_zero]

theorem pack_right (u : Pictures) (x : L) :
    pack u (mix 63 (encode x)) = halfPair u true x := by
  rw [pack, pad_other _ _ (complement_out x), mix_cancel, pad_encode, zero_add]

theorem pack_bounded {u : Pictures} {B : ℝ} (h : Diamond u B) (i : H) :
    |pack u i| ≤ B := by
  have hpair (b : Bool) (x : L) : |halfPair u b x| ≤ B := by
    rw [halfPair, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, show |sign b| = 1 by cases b <;> norm_num [sign], one_mul, mul_comm]
    exact h _
  by_cases hi : ∃ x, encode x = i
  · obtain ⟨x,rfl⟩ := hi
    rw [pack_left]; exact hpair _ _
  · by_cases hj : ∃ x, encode x = mix 63 i
    · obtain ⟨x,hx⟩ := hj
      rw [show i = mix 63 (encode x) by rw [hx,mix_cancel], pack_right]
      exact hpair _ _
    · rw [pack, pad_other _ _ hi, pad_other _ _ hj, add_zero, abs_zero]
      have hx := h (encoding.symm 0)
      linarith [abs_nonneg (u false (encoding.symm 0)), abs_nonneg (u true (encoding.symm 0))]

def unpack (z : H → ℝ) (b : Bool) (p : Cell) := recover b z (site p)

theorem two_pictures (u : Pictures) : unpack (baguaAverage (pack u)) = u := by
  funext b p
  rw [unpack, site, fold, pack_left, pack_right]
  cases b <;> simp only [halfPair, encoding.symm_apply_apply, sign, Bool.false_eq_true,
    ↓reduceIte] <;> ring

theorem abs_butterfly (a b : ℝ) : |a + b| + |a - b| = 2 * max |a| |b| := by
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

/-- The bound is exact for deterministic synthesis in the raw sup-norm box. -/
theorem box_iff (u : Pictures) (B : ℝ) :
    (∃ y : H → ℝ, (∀ i, |y i| ≤ B) ∧ unpack (baguaAverage y) = u) ↔ Diamond u B := by
  constructor
  · rintro ⟨y,hy,rfl⟩ p
    simp only [unpack,fold,sign,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,
      ← sub_eq_add_neg,abs_butterfly]
    exact mul_le_mul_of_nonneg_left (max_le (hy _) (hy _)) (by norm_num)
  · intro h
    exact ⟨pack u,pack_bounded h,two_pictures u⟩

theorem unpack_close {y z : H → ℝ} {e : ℝ} (h : ∀ i, |y i - z i| ≤ e)
    (b : Bool) (p : Cell) :
    |unpack (baguaAverage y) b p - unpack (baguaAverage z) b p| ≤ 2 * e := by
  let i := site p
  let j := mix 63 i
  simp only [unpack,fold]
  rw [show y i + sign b * y j - (z i + sign b * z j) =
      (y i - z i) + sign b * (y j - z j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,show |sign b| = 1 by cases b <;> norm_num [sign],one_mul,two_mul]
  exact add_le_add (h _) (h _)

/-- This quantity reads only the 32 channels belonging to the specified parity. -/
def fromPrimes (S : Finset ℕ) (a : ℕ → ℝ) (r : ℕ)
    (p : ℕ → H → CellPick r) : Pictures :=
  unpack (bary S a (fun d => baguaAverage (actualRead baguaLevel r p d)))

def TwoPictures (ε t : ℝ) (r U : ℕ) (T : Finset ℕ) : Prop :=
  ∀ F : Finset ℕ, F.card < witnessCount ε U →
  ∀ (p₀ : ℕ → H → CellPick r) (u : Pictures),
    Diamond u (1/7100000 * meshScale 1 (r^4)) →
    ∃ a : ℕ → ℝ,
      (∀ d, 0 ≤ a d ∧ a d ≤ (↑(witnessCount ε U - F.card):ℝ)⁻¹) ∧
      (∀ d ∉ T \ F, a d = 0) ∧ (∑ d ∈ T \ F, a d) = 1 ∧
      fromPrimes (T \ F) a r p₀ = u ∧
      ∀ (p : ℕ → H → CellPick r) (b : Bool) (x : Cell),
        |fromPrimes (T \ F) a r p b x - u b x| ≤ t * meshScale 1 (r^4)

theorem from_fixed {ε t : ℝ} {r U : ℕ} {T : Finset ℕ}
    (h : FixedAverages ε (t/2) r U T) : TwoPictures ε t r U T := by
  intro F hF p₀ u hu
  obtain ⟨a,hc,hs,hm,_,hw,hp⟩ := h F hF p₀ (pack u) (pack_bounded hu)
  refine ⟨a,hc,hs,hm,?_,?_⟩
  · rw [fromPrimes, hw, two_pictures]
  · intro p b x
    have hd := unpack_close (hp p).1 b x
    rw [two_pictures] at hd
    rw [fromPrimes, bary_walsh]
    exact hd.trans (le_of_eq (by ring))

/-- Direct application of the exact preflight theorem. The distribution is
chosen once, before the variable cell selections and both output parities. -/
theorem h64_two_pictures.{u} {ε t : ℝ} (he : 0 < ε) (ht : 0 < t) :
    OnOneCell.{u} ε baguaLevel fun _ r U S =>
      ∃ T : Finset ℕ, DensePart (1/20000) T S ∧ Controlled r (t/2) T ∧
        Dispersed ε (49/100) (1/7100000) baguaLevel r U T ∧
        FixedAverages ε (t/2) r U T ∧ TwoPictures ε t r U T := by
  apply (h64_fixed.{u} he (show 0 < t/2 by positivity)).post
  rintro _ _ _ _ _ _ _ _ ⟨T,hT,hc,hd,hf⟩
  exact ⟨T,hT,hc,hd,hf,from_fixed hf⟩

end AegisOmega.Transfer
