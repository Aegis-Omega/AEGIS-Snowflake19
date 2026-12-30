/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Certificate
public import AegisTransfer.Readout

/-! A lower bound that counts arbitrary missing coordinates. The count is
separate from the number of primes deleted before the weights are chosen. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 900000

/-- Unnormalized real Walsh synthesis on any list of nineteen labels. -/
def band (e : L → H) (v : L → ℝ) (s : H) : ℝ := ∑ x, W s (e x) * v x

theorem band_sub (e : L → H) (v w : L → ℝ) (s : H) :
    band e (v - w) s = band e v s - band e w s := by
  simp only [band,Pi.sub_apply,mul_sub,sum_sub_distrib]

def onlyParity (b : Bool) (z : H → ℝ) (s : H) : ℝ := if parity s = b then z s else 0

theorem band_inverse (b : Bool) (v : L → ℝ) (x : L) :
    ∑ s ∈ sector b, W s (encode x) * band encode v s = 32 * v x := by
  simp only [band,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,sector_gram]
  simp [ite_mul]

theorem band_injective (b : Bool) {v w : L → ℝ}
    (heq : ∀ s ∈ sector b, band encode v s = band encode w s) : v = w := by
  funext x
  have h : 32 * v x = 32 * w x := by
    rw [← band_inverse b v x, ← band_inverse b w x]
    exact sum_congr rfl fun s hs => by rw [heq s hs]
  linarith

def Checks (b : Bool) (z : H → ℝ) := ∀ s : H,
  (∑ t, (dual b t : ℝ) * z (mix s t)) = 3 * distance b * z s

theorem band_checks (v : L → ℝ) (b : Bool) : Checks b (band encode v) := by
  have cert (x : L) :
      ∑ t, (dual b t : ℝ) * W t (encode x) = 3 * (distance b:ℝ) := by
    simp_rw [← wint_real]
    exact_mod_cast certificate b x
  intro s
  simp only [band,Finset.mul_sum,mix_W]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← cert i, Finset.sum_mul]
  exact sum_congr rfl fun t _ => by ring

theorem parity_add_even (s t : H) (ht : parity t = false) : parity (mix s t) = parity s := by
  have h := mix_W s t 63
  simp only [parity_sign,ht] at h
  cases h1 : parity (mix s t) <;> cases h2 : parity s <;>
    first | rfl | norm_num [h1,h2,sign] at h

theorem restricted_checks (v : L → ℝ) (b : Bool) :
    Checks true (onlyParity b (band encode v)) := by
  intro s
  have h (t : H) :
      (dual true t : ℝ) * onlyParity b (band encode v) (mix s t) =
      if parity s = b then (dual true t : ℝ) * band encode v (mix s t) else 0 := by
    cases ht : parity t
    · simp [onlyParity,parity_add_even s t ht]
    · simp [certificate_support t ht]
  rw [sum_congr rfl (fun t _ => h t)]
  by_cases e : parity s = b
  · simp only [e,↓reduceIte,onlyParity]
    exact band_checks v true s
  · simp [e,onlyParity]

theorem peak_bound {b : Bool} {z : H → ℝ} (hc : Checks b z) (s : H) :
    distance b * |z s| ≤ ∑ i, |z i| := by
  have h : |3 * (distance b:ℝ) * z s| ≤ 3 * ∑ i, |z i| := by
    rw [← hc,Finset.mul_sum,← Equiv.sum_comp (translate s) (fun i => 3 * |z i|)]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t _ => ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    obtain ⟨h1,h2,_⟩ := certificate_norm b t
    rw [abs_le]
    exact_mod_cast And.intro h1 h2
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3 * (distance b:ℝ))] at h
  linarith

/-- L¹ stability on the surviving coordinates, sharp at the threshold. -/
theorem erase_bound {b : Bool} {z : H → ℝ} (hc : Checks b z) (F : Finset H) :
    ((distance b:ℝ) - F.card) * (∑ i, |z i|) ≤
      distance b * (∑ i ∈ univ \ F, |z i|) := by
  have hh := sum_le_sum (s := F) (fun s _ => peak_bound hc s)
  rw [← Finset.mul_sum, sum_const, nsmul_eq_mul] at hh
  have hsum := sum_sdiff (f := fun i => |z i|) (subset_univ F)
  have he := congrArg (fun a : ℝ => (distance b : ℝ) * a) hsum
  linarith

theorem erased_zero {b : Bool} {z : H → ℝ} (hc : Checks b z)
    {F : Finset H} (hf : F.card < distance b) (hz : ∀ s ∉ F, z s = 0) :
    ∀ s, z s = 0 := by
  have hsum : ∑ s ∈ univ \ F, |z s| = 0 := sum_eq_zero fun s hs => by
    rw [hz s (mem_sdiff.mp hs).2,abs_zero]
  have h := erase_bound hc F
  rw [hsum,mul_zero] at h
  have hpos : 0 < (distance b:ℝ) - F.card := sub_pos.mpr (by exact_mod_cast hf)
  have he : (∑ i, |z i|) ≤ 0 := le_of_not_gt (fun hgt => (not_lt.mpr h) (mul_pos hpos hgt))
  intro s
  exact abs_nonpos_iff.mp ((single_le_sum (f := fun i => |z i|)
    (fun _ _ => abs_nonneg _) (mem_univ s)).trans he)

theorem seven_erasures {v w : L → ℝ} {F : Finset H} (hf : F.card ≤ 7)
    (hz : ∀ s ∉ F, band encode v s = band encode w s) : v = w := by
  have h := erased_zero (band_checks (v - w) false) (F := F)
    (show F.card < 8 by omega) (fun s hs => by rw [band_sub,hz s hs,sub_self])
  exact band_injective false fun s _ => sub_eq_zero.mp ((band_sub _ _ _ _).symm.trans (h s))

theorem three_erasures_per_sector (b : Bool) {v w : L → ℝ} {F : Finset H}
    (hf : (F ∩ sector b).card ≤ 3)
    (hz : ∀ s ∈ sector b, s ∉ F → band encode v s = band encode w s) : v = w := by
  have hh : ∀ s ∉ F ∩ sector b, onlyParity b (band encode (v-w)) s = 0 := by
    intro s hs
    by_cases hb : parity s = b
    · have hm := (mem_sector b s).mpr hb
      simp only [onlyParity, hb, ↓reduceIte, band_sub, hz s hm (fun h => hs (mem_inter.mpr ⟨h,hm⟩)), sub_self]
    · simp [onlyParity,hb]
  have h := erased_zero (restricted_checks (v-w) b) (F := F ∩ sector b)
    (show (F ∩ sector b).card < 4 by omega) hh
  apply band_injective b
  intro s hs
  have hx := h s
  simpa [onlyParity,(mem_sector b s).mp hs,band_sub,sub_eq_zero] using hx

def testFlat (x : L) : ℝ := if x ∈ flat then 1 else 0

theorem sharp_erasure_witness :
    testFlat ≠ 0 ∧ (∀ s, band encode testFlat s ≠ 0 ↔ s ∈ visible) ∧
    visible.card = 8 ∧ ∀ b, (visible ∩ sector b).card = 4 := by
  refine ⟨?_,?_,flat_sizes.2.1,?_⟩
  · intro h
    have h2 := congrFun h 2
    norm_num [testFlat,flat] at h2
  · intro s
    have he : band encode testFlat s = ((∑ x ∈ flat, wint s (encode x) : ℤ) : ℝ) := by
      simp [band,testFlat,mul_ite,wint_real]
    rw [he,Int.cast_ne_zero]
    exact flat_certificate s
  · intro b
    cases b
    · exact flat_sizes.2.2.1
    · exact flat_sizes.2.2.2

end AegisOmega.Transfer
