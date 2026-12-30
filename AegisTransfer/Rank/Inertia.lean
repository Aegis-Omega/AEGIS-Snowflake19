/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.Kernel

/-! Five positive and five negative directions force rank at least five on either side. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.Resonance.RankFive
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def pick (p : Bool) (i : Fin 5) : L :=
  if p then ![3,7,10,13,16] i else ![4,8,9,14,15] i

def amount (i : Fin 5) : ℤ := ![2,5,1,7,3] i

theorem signs : (∀ p i j, pick p i = pick p j ↔ i = j) ∧
    (∀ i, 0 < amount i) ∧
    (∀ i, weight (pick true i) = amount i) ∧
    (∀ i, weight (pick false i) = - amount i) := by decide

theorem rank_compression {I J : Type*} [Fintype I] [Fintype J]
    (B : Matrix J I ℂ) (X : Matrix I I ℂ) :
    (B * X * Bᴴ).rank ≤ X.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem active (z : ℂ) (hz : z ≠ 0) (hs : star z = z) :
    ∃ p : Bool, ∀ i, 0 < z * (32 * (weight (pick p i):ℂ)) := by
  have hi : z.im = 0 := by
    have hh := congrArg Complex.im hs
    simp at hh
    linarith
  have hn : z.re ≠ 0 := fun h => hz <| Complex.ext h hi
  rcases lt_or_gt_of_ne hn with h|h
  · refine ⟨false,fun i => ?_⟩
    have hi' := signs.2.1 i
    rw [signs.2.2.2 i,Complex.pos_iff]
    simp [hi]
    nlinarith [show (0:ℝ) < amount i from by exact_mod_cast hi']
  · refine ⟨true,fun i => ?_⟩
    have hi' := signs.2.1 i
    rw [signs.2.2.1 i,Complex.pos_iff]
    simp [hi]
    nlinarith [show (0:ℝ) < amount i from by exact_mod_cast hi']

theorem inertia {X Y : Matrix L L ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hn : quiet (X-Y)) (hne : X ≠ Y) : 5 ≤ X.rank := by
  obtain ⟨z,h⟩ := (kernel_iff _).mp hn
  have hz : z ≠ 0 := by
    intro e
    rw [e,zero_smul] at h
    exact hne (sub_eq_zero.mp h)
  have hs : star z = z := by
    have eq := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_sub, hx.isHermitian.eq, hy.isHermitian.eq,
      Matrix.conjTranspose_smul, hermitian,h] at eq
    exact smul_left_injective _ nonzero eq.symm
  obtain ⟨p,hp⟩ := active z hz hs
  have he : inBasis X - inBasis Y = z • diagonal (fun i => (32:ℂ) * (weight i:ℂ)) := by
    rw [← basis_g]
    change basis * X * basisᴴ - basis * Y * basisᴴ = z • (basis * G * basisᴴ)
    rw [← Matrix.sub_mul,← Matrix.mul_sub,h,Matrix.mul_smul,Matrix.smul_mul]
  have hh : (inBasis X).submatrix (pick p) (pick p) =
      diagonal (fun i => z * (32 * (weight (pick p i) : ℂ))) +
        (inBasis Y).submatrix (pick p) (pick p) := by
    apply sub_eq_iff_eq_add.mp
    change (inBasis X - inBasis Y).submatrix (pick p) (pick p) = _
    rw [he]
    ext i j : 1
    simp [Matrix.diagonal_apply,signs.1 p i j, mul_ite]
  have hd : ((inBasis X).submatrix (pick p) (pick p)).PosDef := by
    rw [hh]
    exact (Matrix.PosDef.diagonal hp).add_posSemidef
      ((hy.mul_mul_conjTranspose_same basis).submatrix _)
  have r := Matrix.rank_of_isUnit _ hd.isUnit
  rw [Fintype.card_fin] at r
  exact r.ge.trans ((Matrix.rank_submatrix_le (inBasis X) _ _).trans
    (rank_compression basis X))

theorem unique {X Y : Matrix L L ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hn : quiet (X-Y)) (hr : X.rank ≤ 4) : X = Y := by
  by_contra hne
  exact (show ¬(5:ℕ) ≤ 4 by decide) ((inertia hx hy hn hne).trans hr)

end AegisOmega.Transfer.Resonance.RankFive
