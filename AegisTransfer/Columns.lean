/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Readout

/-! The same weights encode both real and imaginary parts of a complex column.
No independent choice of prime distribution is made for its two parities. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset AegisOmega.KernelMean.Packet.Dyadic CleanRH.Snowflake19
open scoped Matrix ComplexOrder MatrixOrder
set_option maxHeartbeats 740000

abbrev Pick (r : ℕ) := ℕ → H → CellPick r
abbrev Weights := ℕ → ℝ

def legal (S : Finset ℕ) (k : ℕ) (a : Weights) :=
  (∀ d, 0 ≤ a d ∧ a d ≤ (k:ℝ)⁻¹) ∧
  (∀ d ∉ S, a d = 0) ∧ (∑ d ∈ S, a d) = 1

def radius (r : ℕ) : ℝ := 1/7100000 * meshScale 1 (r^4)

theorem radius_pos {r : ℕ} (hr : 1 < r) : 0 < radius r :=
  mul_pos (by norm_num) (meshScale_pos (Nat.one_lt_pow (by decide) hr))

def parts (r : ℕ) (v : L → ℂ) : Pictures := fun b p =>
  radius r * (if b then (v (encoding p)).im else (v (encoding p)).re)

def assemble (r : ℕ) (u : Pictures) (i : L) : ℂ :=
  ((u false (encoding.symm i) / radius r : ℝ) : ℂ) +
  ((u true (encoding.symm i) / radius r : ℝ) : ℂ) * Complex.I

theorem parts_fit {r : ℕ} (hr : 1 < r) {v : L → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1) :
    Diamond (parts r v) (radius r) := by
  intro p
  simp only [parts, Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_pos (radius_pos hr)]
  have h1 := (Complex.abs_re_le_norm (v (encoding p))).trans (hv _)
  have h2 := (Complex.abs_im_le_norm (v (encoding p))).trans (hv _)
  rw [two_mul]
  exact add_le_add (mul_le_of_le_one_right (radius_pos hr).le h1)
    (mul_le_of_le_one_right (radius_pos hr).le h2)

theorem assemble_parts {r : ℕ} (hr : 1 < r) (v : L → ℂ) :
    assemble r (parts r v) = v := by
  funext i
  simp only [assemble,parts,Bool.false_eq_true,↓reduceIte,encoding.apply_symm_apply,
    mul_div_cancel_left₀ _ (radius_pos hr).ne', Complex.re_add_im]

def readColumn (S : Finset ℕ) (a : Weights) (r : ℕ) (p : Pick r) : L → ℂ :=
  assemble r (fromPrimes S a r p)

theorem assemble_close {r : ℕ} (hr : 1 < r) {u v : Pictures} {η : ℝ}
    (h : ∀ b p, |u b p - v b p| ≤ (η / 14200000) * meshScale 1 (r^4)) (i : L) :
    ‖assemble r u i - assemble r v i‖ ≤ η := by
  have bnd (b : Bool) :
      |u b (encoding.symm i) / radius r - v b (encoding.symm i) / radius r| ≤ η/2 := by
    rw [← sub_div, abs_div, abs_of_pos (radius_pos hr), div_le_iff₀ (radius_pos hr)]
    exact (h b _).trans (le_of_eq (by rw [radius]; ring))
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [show η = η/2 + η/2 by ring]
  simpa [assemble] using add_le_add (bnd false) (bnd true)

/-- Joint column readout from the actual arithmetic functions of `h64_fixed`. -/
theorem column_law {ε η : ℝ} {r U : ℕ} {T F : Finset ℕ} (hr : 1 < r)
    (h : TwoPictures ε (η/14200000) r U T) (hf : F.card < witnessCount ε U)
    (p₀ : Pick r) (v : L → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ a, legal (T \ F) (witnessCount ε U - F.card) a ∧
      readColumn (T \ F) a r p₀ = v ∧
      ∀ (p : Pick r) (i : L), ‖readColumn (T \ F) a r p i - v i‖ ≤ η := by
  obtain ⟨a,hc,hs,hm,he,hp⟩ := h F hf p₀ (parts r v) (parts_fit hr hv)
  refine ⟨a,⟨hc,hs,hm⟩,?_,?_⟩
  · rw [readColumn, he, assemble_parts hr]
  · intro p i
    have hy := assemble_close hr (hp p) i
    rw [assemble_parts hr] at hy
    exact hy

/-- The norm bound is uniform over all density matrices and all finite dimensions. -/
theorem unit_entries {I : Type*} [Fintype I] (B : Matrix I I ℂ)
    (h : (B * Bᴴ).trace = 1) (i j : I) : ‖B i j‖ ≤ 1 := by
  have e : ∑ x, ∑ y, Complex.normSq (B x y) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one, ← h, Matrix.trace]
    simp only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_comm _ _
  have h1 : Complex.normSq (B i j) ≤ ∑ y, Complex.normSq (B i y) :=
    single_le_sum (f := fun y => Complex.normSq (B i y))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ j)
  have h2 : (∑ y, Complex.normSq (B i y)) ≤ ∑ x, ∑ y, Complex.normSq (B x y) :=
    single_le_sum (f := fun x => ∑ y, Complex.normSq (B x y))
      (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (mem_univ i)
  have h3 := h1.trans (h2.trans e.le)
  rw [Complex.normSq_eq_norm_sq] at h3
  nlinarith

theorem density_factor {I : Type*} [Fintype I] [DecidableEq I] (ρ : Matrix I I ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ B : Matrix I I ℂ, B * Bᴴ = ρ ∧ ∀ i j, ‖B i j‖ ≤ 1 := by
  let B := CFC.sqrt ρ
  have hh : 0 ≤ B := CFC.sqrt_nonneg _
  have hs : Bᴴ = B := (IsSelfAdjoint.of_nonneg hh).star_eq
  have he : B * Bᴴ = ρ := by rw [hs]; exact CFC.sqrt_mul_sqrt_self ρ hp.nonneg
  exact ⟨B, he, unit_entries B (by rw [he,ht])⟩

end AegisOmega.Transfer
