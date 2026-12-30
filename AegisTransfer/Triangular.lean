/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Switch

/-! A triangular decoder in Walsh degree at most two. Erasure positions can be
arbitrary. Each unknown uses a square whose four observations survive. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset AegisOmega.KernelMean.Packet.Dyadic
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

def fstBit (x : L) : H := ([0, 2, 32, 2, 4, 1, 1, 1, 1, 1, 8, 8, 4, 2, 8, 2, 16, 4, 16] : List H).getD x.val 0
def sndBit (x : L) : H := ([0, 4, 0, 0, 16, 0, 16, 32, 2, 4, 32, 16, 8, 8, 0, 32, 0, 0, 32] : List H).getD x.val 0

def unitOrZero (u : H) := u.val ∈ ([0,1,2,4,8,16,32] : List ℕ)
instance (u : H) : Decidable (unitOrZero u) := by unfold unitOrZero; infer_instance

theorem quadratic : ∀ x : L,
    unitOrZero (fstBit x) ∧ unitOrZero (sndBit x) ∧ thin x = mix (fstBit x) (sndBit x) := by
  decide

def fee (x : L) : ℕ :=
  if fstBit x = 0 then 43 else if sndBit x = 0 then 5 else 1

def above (x : L) : Finset L :=
  univ.filter fun y =>
    wint (fstBit x) (thin y) = wint (fstBit x) (thin x) ∧
    wint (sndBit x) (thin y) = wint (sndBit x) (thin x)

/-- The upper neighbours of a pair are empty, a singleton has four, and
the constant term sees all six singletons and twelve pairs. -/
theorem triangular : ∀ x : L,
    x ∈ above x ∧ (∑ y ∈ (above x).erase x, fee y) + 1 = fee x := by decide

theorem neighbours_lt {x y : L} (h : y ∈ (above x).erase x) : fee y < fee x := by
  have h1 : fee y ≤ ∑ z ∈ (above x).erase x, fee z :=
    single_le_sum (f := fee) (fun _ _ => Nat.zero_le _) h
  have h2 := (triangular x).2
  omega

theorem survivor (F : Finset H) (hf : F.card ≤ 15) (a b : H) :
    ∃ s, s ∉ F ∧ mix a s ∉ F ∧ mix b s ∉ F ∧ mix (mix a b) s ∉ F := by
  let G := F ∪ F.image (mix a) ∪ F.image (mix b) ∪ F.image (mix (mix a b))
  have hG : G.card < (univ : Finset H).card := by
    dsimp only [G]
    rw [card_univ,Fintype.card_fin]
    have h1 := card_union_le F (F.image (mix a))
    have h2 := card_union_le (F ∪ F.image (mix a)) (F.image (mix b))
    have h3 := card_union_le (F ∪ F.image (mix a) ∪ F.image (mix b)) (F.image (mix (mix a b)))
    have h4 : ∀ u : H, (F.image (mix u)).card ≤ F.card := fun _ => card_image_le
    have h5 := h4 a
    have h6 := h4 b
    have h7 := h4 (mix a b)
    omega
  have hn : ¬ univ ⊆ G := fun h => not_lt_of_ge (card_le_card h) hG
  obtain ⟨s,_,hs⟩ := not_subset.mp hn
  have hin (u : H) (h : mix u s ∈ F) : s ∈ F.image (mix u) :=
    mem_image.mpr ⟨_,h,mix_cancel _ _⟩
  simp only [G,mem_union,not_or] at hs
  exact ⟨s,hs.1.1.1,fun h => hs.1.1.2 (hin a h),fun h => hs.1.2 (hin b h),
    fun h => hs.2 (hin _ h)⟩

def coeff (a : H) (x : L) : ℝ := W a (thin x)

theorem gate_product (x y : L) :
    let a := fstBit x
    let b := sndBit x
    1 + coeff a x * coeff a y + coeff b x * coeff b y +
      (coeff a x * coeff b x) * (coeff a y * coeff b y) =
      if y ∈ above x then 4 else 0 := by
  have h : ∀ i j : L,
      1 + wint (fstBit i) (thin i) * wint (fstBit i) (thin j) +
      wint (sndBit i) (thin i) * wint (sndBit i) (thin j) +
      (wint (fstBit i) (thin i) * wint (sndBit i) (thin i)) *
      (wint (fstBit i) (thin j) * wint (sndBit i) (thin j)) =
      if j ∈ above i then 4 else 0 := by decide
  dsimp only [coeff]
  simp_rw [← wint_real]
  exact_mod_cast h x y

def squareRead (x : L) (s : H) (z : H → ℝ) : ℝ :=
  let a := fstBit x
  let b := sndBit x
  z s + coeff a x * z (mix a s) + coeff b x * z (mix b s) +
    (coeff a x * coeff b x) * z (mix (mix a b) s)

theorem square_sum (x : L) (s : H) (v : L → ℝ) :
    squareRead x s (band thin v) = 4 * ∑ y ∈ above x, W s (thin y) * v y := by
  unfold squareRead
  dsimp only [band,above]
  rw [sum_filter]
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have h := gate_product x y
  simp only [above,mem_filter,mem_univ,true_and,coeff] at h
  simp only [mix_W,coeff]
  split <;> split_ifs at h <;>
    linear_combination W s (thin y) * v y * h

theorem square_bound {δ : ℝ} {z : H → ℝ} {F : Finset H} (hf : F.card ≤ 15)
    (h : ∀ s ∉ F, |z s| ≤ δ) (x : L) :
    ∃ s, |squareRead x s z| ≤ 4 * δ := by
  obtain ⟨s,hs,ha,hb,hc⟩ := survivor F hf (fstBit x) (sndBit x)
  refine ⟨s,?_⟩
  unfold squareRead
  dsimp only
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hx (u : H) : |coeff u x| = 1 := bagua_abs _ _
  simp only [abs_mul,hx,one_mul]
  linarith [abs_add_le (z s) (coeff (fstBit x) x * z (mix (fstBit x) s)),
    show |coeff (fstBit x) x * z (mix (fstBit x) s)| ≤ δ by
      rw [abs_mul,hx,one_mul]; exact h _ ha,
    h _ hs,h _ hb,h _ hc]

theorem triangular_bound {v : L → ℝ} {F : Finset H} {δ : ℝ} (hf : F.card ≤ 15)
    (h : ∀ s ∉ F, |band thin v s| ≤ δ) (x : L) :
    |v x| ≤ fee x * δ := by
  induction x using (measure fee).wf.induction with
  | h x ih =>
    obtain ⟨s,hs⟩ := square_bound hf h x
    rw [square_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hs
    let g := fun y => W s (thin y) * v y
    have h0 : |∑ y ∈ above x, g y| ≤ δ := by dsimp only [g]; linarith
    have hc : |∑ y ∈ (above x).erase x, g y| ≤
        (↑(∑ y ∈ (above x).erase x, fee y) : ℝ) * δ := by
      rw [Nat.cast_sum, Finset.sum_mul]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y hy => ?_)
      dsimp only [g]
      rw [abs_mul, show |W s (thin y)| = 1 from bagua_abs _ _,one_mul]
      exact ih y (neighbours_lt hy)
    have hx : |g x| = |v x| := by
      dsimp only [g]
      rw [abs_mul, show |W s (thin x)| = 1 from bagua_abs _ _,one_mul]
    rw [← hx, ← (triangular x).2, Nat.cast_add, Nat.cast_one,add_mul,one_mul,add_comm]
    have hd := sum_erase_add _ g (triangular x).1
    have eq : g x = (∑ y ∈ above x, g y) - (∑ y ∈ (above x).erase x, g y) :=
      eq_sub_of_add_eq' hd
    rw [eq]
    exact (abs_sub _ _).trans (add_le_add h0 hc)

theorem fifteen_erasures {v w : L → ℝ} {F : Finset H} (hf : F.card ≤ 15)
    (hz : ∀ s ∉ F, band thin v s = band thin w s) : v = w := by
  funext x
  have hb : ∀ s ∉ F, |band thin (v-w) s| ≤ 0 :=
    fun s hs => by rw [band_sub,hz s hs,sub_self,abs_zero]
  have h := triangular_bound hf hb x
  rw [mul_zero,Pi.sub_apply] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end AegisOmega.Transfer
