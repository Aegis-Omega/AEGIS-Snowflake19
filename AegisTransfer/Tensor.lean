/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module
public import AegisTransfer.Rigidity

/-! Complex isometric transport, including arbitrary finite reference systems.
The state is the whole density matrix; its diagonal alone is not assumed to be complete. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Matrix Finset
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 880000
set_option maxRecDepth 8000

section Calculus
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def liftOp (A : Matrix J I ℂ) (ρ : Matrix I I ℂ) := A * ρ * Aᴴ

def pullOp (A : Matrix J I ℂ) (Y : Matrix J J ℂ) := Aᴴ * Y * A

theorem lift_pull (A : Matrix J I ℂ) (h : Aᴴ * A = 1) (ρ : Matrix I I ℂ) :
    pullOp A (liftOp A ρ) = ρ := by
  rw [pullOp, liftOp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h,
    Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

theorem lift_trace (A : Matrix J I ℂ) (h : Aᴴ * A = 1) (ρ : Matrix I I ℂ) :
    (liftOp A ρ).trace = ρ.trace := by
  rw [liftOp, trace_mul_cycle, h, Matrix.one_mul]

theorem lift_product (A : Matrix J I ℂ) (h : Aᴴ * A = 1) (ρ σ : Matrix I I ℂ) :
    liftOp A ρ * liftOp A σ = liftOp A (ρ * σ) := by
  simp only [liftOp, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ A, h, Matrix.one_mul]

theorem lift_pair (A : Matrix J I ℂ) (h : Aᴴ * A = 1) (ρ σ : Matrix I I ℂ) :
    ((liftOp A ρ)ᴴ * liftOp A σ).trace = (ρᴴ * σ).trace := by
  have hr : (liftOp A ρ)ᴴ = liftOp A ρᴴ := by
    rw [liftOp, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
      ← Matrix.mul_assoc, liftOp]
  rw [hr, lift_product A h, lift_trace A h]

/-- The reference may be entangled with the 19-dimensional input. -/
def extendBy (A : Matrix J I ℂ) (D : Type*) [DecidableEq D] : Matrix (J × D) (I × D) ℂ :=
  A ⊗ₖ (1 : Matrix D D ℂ)

omit [Fintype I] in
theorem tensor_iso {I' J' : Type*} [Fintype J'] [DecidableEq I']
    (A : Matrix J I ℂ) (B : Matrix J' I' ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA, hB, one_kronecker_one]

omit [Fintype I] in
theorem extend_iso (A : Matrix J I ℂ) (h : Aᴴ * A = 1)
    (D : Type*) [Fintype D] [DecidableEq D] :
    (extendBy A D)ᴴ * extendBy A D = 1 :=
  tensor_iso A 1 h (by simp)

theorem transport (A : Matrix J I ℂ) (h : Aᴴ * A = 1)
    (ρ : Matrix I I ℂ) :
    pullOp A (liftOp A ρ) = ρ ∧
    (liftOp A ρ).trace = ρ.trace ∧
    (ρ.PosSemidef → (liftOp A ρ).PosSemidef) ∧
    (∀ σ, ((liftOp A ρ)ᴴ * liftOp A σ).trace = (ρᴴ * σ).trace) :=
  ⟨lift_pull A h ρ, lift_trace A h ρ, fun hp => hp.mul_mul_conjTranspose_same A, lift_pair A h ρ⟩

end Calculus

/-- A diagonal complex filter following the normalized six-site Walsh transform. -/
def filtered (a : H → ℂ) : Matrix H L ℂ := Matrix.of fun s x =>
  a s * (W s (encode x) : ℂ) / 8

def full : Matrix H L ℂ := filtered (fun _ => 1)

def half (b : Bool) : Matrix H L ℂ :=
  filtered (fun s => if parity s = b then (Real.sqrt 2 : ℂ) else 0)

theorem filtered_entry (a : H → ℂ) (x y : L) :
    ((filtered a)ᴴ * filtered a) x y =
      ((↑(∑ s, Complex.normSq (a s) * W s (encode x) * W s (encode y))) : ℂ) / 64 := by
  rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_div]
  refine sum_congr rfl fun s _ => ?_
  simp only [filtered, conjTranspose_apply, of_apply, Complex.star_def, map_div₀, map_mul,
    map_ofNat, Complex.conj_ofReal, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  ring

/-- Classification for arbitrary complex gains. Phases are unconstrained. -/
theorem filter_iff (a : H → ℂ) (p : ℝ) :
    (filtered a)ᴴ * filtered a = (p : ℂ) • (1 : Matrix L L ℂ) ↔
    ∃ d : ℝ, ∀ s, Complex.normSq (a s) = p + d * W s 63 := by
  have he : (filtered a)ᴴ * filtered a = (p : ℂ) • (1 : Matrix L L ℂ) ↔
      Tight (fun s => Complex.normSq (a s)) (64*p) := by
    rw [← Matrix.ext_iff]
    unfold Tight
    refine forall_congr' fun x => forall_congr' fun y => ?_
    rw [filtered_entry, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, div_eq_iff (by norm_num : (64:ℂ) ≠ 0)]
    by_cases e : x = y
    · simp only [e, ↓reduceIte, mul_one]
      rw [mul_comm (p:ℂ)]
      norm_cast
    · simp only [e, ↓reduceIte, mul_zero, zero_mul]
      norm_cast
  rw [he, tight_iff]
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d / 64, fun s => by linarith [hd s]⟩
  · rintro ⟨d,hd⟩
    exact ⟨64 * d, fun s => by rw [hd]; ring⟩

theorem full_iso : fullᴴ * full = 1 := by
  have h := (filter_iff (fun _ => (1:ℂ)) 1).mpr ⟨0, fun _ => by simp⟩
  simpa [full] using h

theorem half_iso (b : Bool) : (half b)ᴴ * half b = 1 := by
  let a := fun s => if parity s = b then (Real.sqrt 2 : ℂ) else 0
  have h : (filtered a)ᴴ * filtered a = ((1:ℝ) : ℂ) • (1 : Matrix L L ℂ) := by
    apply (filter_iff a 1).mpr
    refine ⟨sign b, fun s => ?_⟩
    rw [← select]
    dsimp only [a]
    split
    · rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num)]
    · simp
  simpa [half,a] using h

theorem half_rotates (b : Bool) (s : H) (x : L) :
    half b (roll s) (8*x) = half b s x := by
  simp only [half,filtered,of_apply,encode_rotates,parity_roll,W_roll]

theorem half_support (b : Bool) (s : H) (hs : s ∉ sector b) (x : L) :
    half b s x = 0 := by
  simp only [mem_sector] at hs
  simp [half, filtered, hs]

/-- Decoding works for each branch on arbitrary joint matrices, before and after
normalizing a physical density operator. Trace, positivity and pairings survive. -/
theorem tensor_reconstruction (b : Bool) (D : Type*) [DecidableEq D] [Fintype D]
    (ρ : Matrix (L × D) (L × D) ℂ) :
    let A := extendBy (half b) D
    pullOp A (liftOp A ρ) = ρ ∧
    (liftOp A ρ).trace = ρ.trace ∧
    (ρ.PosSemidef → (liftOp A ρ).PosSemidef) ∧
    (∀ σ, ((liftOp A ρ)ᴴ * liftOp A σ).trace = (ρᴴ * σ).trace) :=
  transport _ (extend_iso _ (half_iso b) D) ρ

end AegisOmega.Transfer
