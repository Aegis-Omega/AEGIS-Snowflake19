/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.Conditional

/-! A single classical bit suffices for unconditioned physical testing. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.PhysicalCriterion
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open scoped Kronecker
variable {M : Finset H} {c : ℝ}
abbrev Tagged := Matrix (L × Bool) (L × Bool) ℂ

def face (A : Single) : Matrix L L ℂ := A.submatrix (fun x => (x,())) (fun x => (x,()))

def tag (b : Bool) : Matrix Bool Bool ℂ :=
  diagonal (fun k => if k = b then 1 else 0)

def flag (A B : Single) : Tagged :=
  face A ⊗ₖ tag true + face B ⊗ₖ tag false

theorem tag_positive (b : Bool) : (tag b).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro k
  cases k <;> cases b <;> simp

theorem flag_positive {A B : Single} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (flag A B).PosSemidef :=
  ((ha.submatrix _).kronecker (tag_positive _)).add ((hb.submatrix _).kronecker (tag_positive _))

theorem flag_entry (A B : Single) (x y : L) (i j : Bool) :
    flag A B (x,i) (y,j) = if i = j then (if i then A else B) (x,()) (y,()) else 0 := by
  cases i <;> cases j <;>
    simp [flag,tag,face,kroneckerMap_apply]

theorem flag_trace (A B : Single) : (flag A B).trace = A.trace + B.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fintype.sum_unique,
    Fintype.sum_bool,flag_entry,↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib]

theorem flag_distinct {A B : Single} (hn : A ≠ B) : flag A B ≠ flag B A := by
  intro h
  apply hn
  ext ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩ : 1
  simpa only [flag_entry,↓reduceIte] using
    congrArg (fun T : Tagged => T (x,true) (y,true)) h

theorem flag_same {A B : Single} (he : viewAt M c A = viewAt M c B) :
    reading true M (flag A B) c = reading true M (flag B A) c := by
  ext ⟨s,i⟩ ⟨t,j⟩ : 1
  apply mul_left_cancel₀ (by norm_num : (64:ℂ) ≠ 0)
  rw [← Response.response,← Response.response]
  have hh : (Response.matrix M c *ᵥ Response.slice A () ()) (s,t) =
      (Response.matrix M c *ᵥ Response.slice B () ()) (s,t) := by
    unfold viewAt at he
    rw [Response.response,Response.response,he]
  have zz (X Y : Single) (i j : Bool) :
      Response.slice (flag X Y) i j =
        if i = j then Response.slice (if i then X else Y) () () else 0 := by
    funext ⟨x,y⟩
    by_cases h : i = j <;> simp [Response.slice,flag_entry,h]
  rw [zz,zz]
  by_cases h : i = j
  · subst j
    cases i
    · exact hh.symm
    · exact hh
  · simp [h]

def rawBit (M : Finset H) (c : ℝ) :=
  ∀ A B : Tagged, A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    reading true M A c = reading true M B c → A = B

theorem rawBit_iff (M : Finset H) (c : ℝ) : rawBit M c ↔ Regular M c := by
  constructor
  · intro hi
    by_contra hn
    obtain ⟨A,B,hp,hq,_,_,hne,he⟩ := pair hn
    have ht : (flag A B).trace = (flag B A).trace := by
      rw [flag_trace,flag_trace,add_comm]
    have ha := flag_positive hp hq
    have hb := flag_positive hq hp
    have hz : (flag A B).trace ≠ 0 := by
      intro h
      exact flag_distinct hne ((ha.trace_eq_zero_iff.mp h).trans
        (hb.trace_eq_zero_iff.mp (ht.symm.trans h)).symm)
    obtain ⟨pa,ta⟩ := norm_state ha hz
    obtain ⟨pb,tb⟩ := norm_state hb (ht ▸ hz)
    have heq : reading true M (normalized (flag A B)) c = reading true M (normalized (flag B A)) c := by
      unfold normalized reading
      rw [receive_scale,receive_scale,← ht]
      exact congrArg (fun Y => (flag A B).trace⁻¹ • Y) (flag_same he)
    have hf := hi _ _ pa pb ta tb heq
    unfold normalized at hf
    rw [← ht] at hf
    exact flag_distinct hne (smul_right_injective _ (inv_ne_zero hz) hf)
  · intro hr A B _ _ _ _ he
    exact Response.from_matrix (Response.to_matrix hr) he

end AegisOmega.Transfer.PhysicalCriterion
