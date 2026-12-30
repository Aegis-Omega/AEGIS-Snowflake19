/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Evolution

/-! Minimum-support complex words. Equality in the degree-two erasure bound
forces all nonzero values to agree up to signs, even for complex inputs. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset AegisOmega.KernelMean.Packet.Dyadic
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def wave (v : L → ℂ) (s : H) := ∑ x, (W s (thin x) : ℂ) * v x
def Word (z : H → ℂ) := ∃ v, z = wave v

theorem word_mul_sub {u v : H → ℂ} (hu : Word u) (hv : Word v) (a b : ℂ) :
    Word (fun t => a * u t - b * v t) := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  refine ⟨fun t => a * x t - b * y t, ?_⟩
  funext s
  simp only [wave, Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by ring

theorem word_zero {u : H → ℂ} (h : Word u) {M : Finset H} (hm : M.card ≤ 15)
    (hz : ∀ s ∉ M, u s = 0) : ∀ s, u s = 0 := by
  obtain ⟨v,rfl⟩ := h
  have hw (s) : wave v s = 8 * view ∅ v s := by
    simp only [wave,view,coef,notMem_empty,↓reduceIte,Complex.ofReal_div,
      Complex.ofReal_ofNat,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hq (s) (hs : s ∉ M) : view M v s = view M 0 s := by
    have h' := hz s hs
    rw [hw] at h'
    have he := (mul_eq_zero.mp h').resolve_left (by norm_num)
    simpa [view,coef,hs] using he
  have hv : v = 0 := by
    rw [← rebuild_view hm v, ← rebuild_view hm (0:L → ℂ)]
    funext x
    unfold rebuild
    rw [repair_congr hm (z := fun s => 8 * (view M v s).re)
      (z' := fun s => 8 * (view M 0 s).re) (fun s hs => by rw [hq s hs])]
    rw [repair_congr hm (z := fun s => 8 * (view M v s).im)
      (z' := fun s => 8 * (view M 0 s).im) (fun s hs => by rw [hq s hs])]
  simp [hv,wave]

def square (x : L) : Finset H := {0,fstBit x,sndBit x,mix (fstBit x) (sndBit x)}

theorem square_card (x : L) : 0 < (square x).card := card_pos.mpr ⟨0, by simp [square]⟩

theorem wave_gate (x y : L) :
    ∑ d ∈ square x, (W d (thin x) : ℂ) * (W d (thin y) : ℂ) =
      if y ∈ above x then ((square x).card:ℂ) else 0 := by
  have test : ∀ x y, ∑ d ∈ square x, wint d (thin x) * wint d (thin y) =
      if y ∈ above x then ((square x).card:ℤ) else 0 := by decide
  simp_rw [← wint_real]
  have he := congrArg (fun z : ℤ => (z:ℂ)) (test x y)
  simpa only [Int.cast_sum,Int.cast_mul,apply_ite (fun z : ℤ => (z:ℂ)),
    Int.cast_natCast,Int.cast_zero,Complex.ofReal_intCast] using he

theorem wave_square (v : L → ℂ) (x : L) (s : H) :
    ∑ d ∈ square x, (W (mix d s) (thin x) : ℂ) * wave v (mix d s) =
    (square x).card * ∑ y ∈ above x, (W s (thin x) : ℂ) * W s (thin y) * v y := by
  simp only [wave, Finset.mul_sum]
  rw [sum_comm]
  have he (y : L) :
      ∑ d ∈ square x, (W (mix d s) (thin x) : ℂ) *
        ((W (mix d s) (thin y) : ℂ) * v y) =
      (if y ∈ above x then ((square x).card:ℂ) else 0) *
        ((W s (thin x) : ℂ) * W s (thin y) * v y) := by
    rw [← wave_gate,Finset.sum_mul]
    refine sum_congr rfl fun d _ => ?_
    simp only [mix_W,Complex.ofReal_mul]
    ring
  simp_rw [he,ite_mul,zero_mul]
  rw [← sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem square_pivot {v : L → ℂ} {x : L} (h : ∀ y ∈ (above x).erase x, v y = 0)
    (s : H) : ∑ d ∈ square x, (W (mix d s) (thin x) : ℂ) * wave v (mix d s) =
      ((square x).card:ℂ) * v x := by
  rw [wave_square, sum_eq_single_of_mem x (triangular x).1]
  · rcases sign_cases s (thin x) with hs|hs <;> simp [hs]
  · intro y hy hyx
    rw [h y (mem_erase.mpr ⟨hyx,hy⟩),mul_zero]

end AegisOmega.Transfer
