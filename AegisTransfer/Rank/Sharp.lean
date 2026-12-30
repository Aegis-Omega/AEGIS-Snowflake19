/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.Reference

/-! Exact positive states demonstrate that the recovery guarantee stops at rank four. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.Resonance.RankFive
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

/-- Two positive five-column realizations. -/
def atom (p : Bool) (x y : L) : ℤ :=
  ∑ i : Fin 5, back x (pick p i) * amount i * back y (pick p i)

theorem atom_delta : ∀ x y : L, atom true x y - atom false x y = 2 * diff x y := by
  intro x
  fin_cases x <;> as_aux_lemma => decide

theorem atom_mass : ∀ p, ∑ x, atom p x x = 254 := by decide

def factor (p : Bool) : Matrix L (Fin 5) ℂ :=
  Matrix.of fun x i => (back x (pick p i):ℂ)

def packet (p : Bool) : Matrix L L ℂ :=
  factor p * diagonal (fun i => (amount i:ℂ) / 254) * (factor p)ᴴ

def state (p : Bool) : Joint Unit := solo (packet p)

theorem packet_entry (p : Bool) (x y : L) : packet p x y = (atom p x y:ℂ) / 254 := by
  unfold packet
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,atom,Int.cast_sum,Int.cast_mul,factor,
    Matrix.of_apply,Matrix.conjTranspose_apply,star_intCast,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem state_positive (p : Bool) : (state p).PosSemidef := by
  have hm (i : Fin 5) : 0 ≤ (amount i:ℂ) / 254 := by
    rw [Complex.nonneg_iff]
    have hi' := signs.2.1 i
    norm_num [div_eq_mul_inv]
    exact_mod_cast hi'.le
  exact ((Matrix.PosSemidef.diagonal hm).mul_mul_conjTranspose_same (factor p)).submatrix _

theorem state_trace (p : Bool) : (state p).trace = 1 := by
  simp only [state,solo,Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,
    Fintype.sum_prod_type,Fintype.sum_unique,packet_entry,← Finset.sum_div,
    ← Int.cast_sum,atom_mass]
  norm_num

theorem state_at_most (p : Bool) : (state p).rank ≤ 5 := by
  refine (Matrix.rank_submatrix_le (packet p) Prod.fst Prod.fst).trans ?_
  unfold packet
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans ?_)
  simpa using Matrix.rank_le_card_width (factor p)

theorem state_delta : state true - state false = ((1:ℂ)/127) • solo G := by
  ext ⟨x,i⟩ ⟨y,j⟩ : 1
  simp only [state,solo,Matrix.sub_apply,Matrix.submatrix_apply,packet_entry,
    Matrix.smul_apply,smul_eq_mul,G,Matrix.of_apply,← sub_div,← Int.cast_sub,atom_delta]
  push_cast
  ring

theorem state_distinct : state true ≠ state false := by
  intro h
  have hd := state_delta
  rw [h,sub_self] at hd
  have he := congrArg (fun Z : Joint Unit => Z (0,()) (5,())) hd
  norm_num [solo,G,sizes.2.2.1] at he

theorem state_same : observe (state true) = observe (state false) := by
  apply sub_eq_zero.mp
  unfold observe
  rw [Resonance.propagate state_delta,null,smul_zero]

theorem state_rank (p : Bool) : (state p).rank = 5 := by
  apply le_antisymm (state_at_most p)
  by_contra! h
  have hl := Nat.le_of_lt_succ h
  cases p
  · exact state_distinct (raw_unique (state_positive _) (state_positive _) hl state_same.symm).symm
  · exact state_distinct (raw_unique (state_positive _) (state_positive _) hl state_same)

/-- Sharp identification threshold for a fixed 44-erasure mask.
Only the first state has a rank constraint. -/
theorem rank_five_boundary.{u} :
    lost.card = 44 ∧ Separates lost ∧
    (∀ (D : Type u) [Fintype D] [DecidableEq D] (X Y : Joint D),
      X.PosSemidef → Y.PosSemidef → X.trace = 1 → Y.trace = 1 →
        (normalized (reading true lost X (1/3)) = normalized (reading true lost Y (1/3)) ↔
          reading true lost X (1/3) = reading true lost Y (1/3)) ∧
        (X.rank ≤ 4 → normalized (reading true lost X (1/3)) =
          normalized (reading true lost Y (1/3)) → X = Y)) ∧
    ∃ X Y : Joint Unit, X.PosSemidef ∧ Y.PosSemidef ∧ X.trace = 1 ∧ Y.trace = 1 ∧
      X.rank = 5 ∧ Y.rank = 5 ∧ X ≠ Y ∧
      reading true lost X (1/3) = reading true lost Y (1/3) ∧
      normalized (reading true lost X (1/3)) = normalized (reading true lost Y (1/3)) := by
  refine ⟨sizes.1,separates,?_,state true,state false,state_positive _,state_positive _,
    state_trace _,state_trace _,state_rank _,state_rank _,state_distinct,state_same,
    congrArg normalized state_same⟩
  intro D _ _ X Y hx hy tx ty
  exact ⟨same_normalization hx tx ty,normalized_unique hx hy tx ty⟩

end AegisOmega.Transfer.Resonance.RankFive
