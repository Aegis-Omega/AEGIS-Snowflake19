/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Columns

/-! Uniform synthesis of finite positive trace-one operators from Prime–Walsh.
A law is shared by all 19 entries and both quadratures of one column slice.
Laws for distinct columns or reference coordinates may differ. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset AegisOmega.KernelMean.Packet.Dyadic
open scoped Matrix ComplexOrder MatrixOrder
set_option maxHeartbeats 750000

theorem product_error {η : ℝ} (a b x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (ha : ‖a - x‖ ≤ η) (hb : ‖b - y‖ ≤ η) :
    ‖a * star b - x * star y‖ ≤ η * (2 + η) := by
  have hy' : ‖b‖ ≤ η + 1 := by
    calc
      _ = ‖b - y + y‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hb hy)
  have hη := (norm_nonneg _).trans ha
  rw [show a * star b - x * star y = (a - x) * star b + x * star (b - y) by rw [star_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star,norm_star]
  exact (add_le_add (mul_le_mul ha hy' (norm_nonneg _) hη)
    (mul_le_mul hx hb (norm_nonneg _) zero_le_one)).trans (le_of_eq (by ring))

theorem gram_error {I : Type*} [Fintype I] {η : ℝ} (A B : Matrix I I ℂ)
    (hB : ∀ i j, ‖B i j‖ ≤ 1) (he : ∀ i j, ‖A i j - B i j‖ ≤ η) (i j : I) :
    ‖(A * Aᴴ) i j - (B * Bᴴ) i j‖ ≤ (Fintype.card I:ℝ) * (η * (2 + η)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h := sum_le_sum (s := (univ : Finset I)) (fun k _ =>
    product_error _ _ _ _ (hB i k) (hB j k) (he i k) (he j k))
  simpa only [sum_const, card_univ, nsmul_eq_mul] using h

abbrev Laws (D : Type*) := D → L × D → Weights

def fromColumns {D : Type*} (S : Finset ℕ) (a : Laws D) (r : ℕ) (p : Pick r) :
    Matrix (L × D) (L × D) ℂ :=
  Matrix.of fun i j => readColumn S (a i.2 j) r p i.1

def synthesis {D : Type*} [Fintype D] (S : Finset ℕ) (a : Laws D) (r : ℕ) (p : Pick r) :=
  let B := fromColumns S a r p
  B * Bᴴ

def Realizes (D : Type*) [Fintype D] [DecidableEq D] (ε η : ℝ)
    (r U : ℕ) (T : Finset ℕ) : Prop :=
  ∀ F : Finset ℕ, F.card < witnessCount ε U →
  ∀ (p₀ : Pick r) (ρ : Matrix (L × D) (L × D) ℂ), ρ.PosSemidef → ρ.trace = 1 →
  ∃ a : Laws D,
    (∀ k j, legal (T \ F) (witnessCount ε U - F.card) (a k j)) ∧
    synthesis (T \ F) a r p₀ = ρ ∧
    ∀ p : Pick r,
      let Y := synthesis (T \ F) a r p
      Y.PosSemidef ∧
      (∀ i j, ‖Y i j - ρ i j‖ ≤ (Fintype.card (L × D):ℝ) * (η * (2 + η))) ∧
      (∀ b : Bool, let Z := branch b Y
                   Z.trace = Y.trace / 2 ∧ pullOp (extendBy (half b) D) ((2:ℂ) • Z) = Y)

theorem realize_of_columns {ε η : ℝ} {r U : ℕ} {T : Finset ℕ}
    (hr : 1 < r) (h : TwoPictures ε (η/14200000) r U T)
    (D : Type*) [Fintype D] [DecidableEq D] : Realizes D ε η r U T := by
  intro F hF p₀ ρ hp ht
  obtain ⟨B,hB,h1⟩ := density_factor ρ hp ht
  have hc (k : D) (j : L × D) :=
    column_law hr h hF p₀ (fun x => B (x,k) j) (fun i => h1 _ _)
  choose a hw h0 he using hc
  have initial : fromColumns (T \ F) a r p₀ = B := by
    ext i j : 1
    exact congrFun (h0 i.2 j) i.1
  refine ⟨a,hw,?_,?_⟩
  · simp only [synthesis,initial,hB]
  · intro p
    let A := fromColumns (T \ F) a r p
    have hae (i j : L × D) : ‖A i j - B i j‖ ≤ η := he i.2 j p i.1
    refine ⟨posSemidef_self_mul_conjTranspose A, ?_, fun b => recover_branch b _⟩
    intro i j
    have hg := gram_error A B h1 hae i j
    rw [hB] at hg
    exact hg

/-- A single family of prime windows works for all finite ancillary spaces.
Weights may change with the deletion, input state, reference index, column and
calibration. They are fixed before variation of the cells or parity readout. -/
theorem h64_tensor.{u,v} {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    OnOneCell.{u} ε baguaLevel fun _ r U S =>
      ∃ T : Finset ℕ, DensePart (1/20000) T S ∧
        Dispersed ε (49/100) (1/7100000) baguaLevel r U T ∧
        FixedAverages ε ((η/14200000)/2) r U T ∧
        TwoPictures ε (η/14200000) r U T ∧
        ∀ (D : Type v) [Fintype D] [DecidableEq D], Realizes D ε η r U T := by
  apply (h64_two_pictures.{u} he (show 0 < η/14200000 by positivity)).post
  rintro _ _ _ _ _ _ hr _ ⟨T,hT,_,hd,hf,hi⟩
  exact ⟨T,hT,hd,hf,hi,fun D _ _ => realize_of_columns hr hi D⟩

end AegisOmega.Transfer
