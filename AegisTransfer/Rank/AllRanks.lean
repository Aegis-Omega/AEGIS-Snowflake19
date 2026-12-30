/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.Compression

/-! Sharp two-rank criterion in every finite reference dimension. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.RankScreen
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open PhysicalCriterion Profiles Resonance.RankFive

variable {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  {M P : Finset H} {c : ℝ} {r k : ℕ} {w : H → H → ℂ}

def pin (I : Type*) [DecidableEq I] (d : D) : Matrix (I × D) (I × Unit) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then (if p.2 = d then 1 else 0) else 0

def appendAt (d : D) (X : Matrix (I × Unit) (I × Unit) ℂ) :=
  pin I d * X * (pin I d)ᴴ

omit [Fintype D] in
theorem append_entry (d : D) (X : Matrix (I × Unit) (I × Unit) ℂ) (x y : I) (i j : D) :
    appendAt d X (x,i) (y,j) = if i = d ∧ j = d then X (x,()) (y,()) else 0 := by
  by_cases hi : i = d <;> by_cases hj : j = d <;>
    simp [appendAt,pin,Matrix.mul_apply,hi,hj,ite_mul,mul_ite,apply_ite star,Fintype.sum_prod_type]

theorem append_trace (d : D) (X : Matrix (I × Unit) (I × Unit) ℂ) :
    (appendAt d X).trace = X.trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,append_entry]

theorem append_normal (d : D) (X : Matrix (I × Unit) (I × Unit) ℂ) :
    normalized (appendAt d X) = appendAt d (normalized X) := by
  unfold normalized
  rw [append_trace]
  simp [appendAt]

theorem append_view (M : Finset H) (c : ℝ) (d : D) (X : Single) :
    reading true M (appendAt d X) c = appendAt d (viewAt M c X) := by
  ext ⟨s,i⟩ ⟨t,j⟩ : 1
  apply mul_left_cancel₀ (by norm_num : (64:ℂ) ≠ 0)
  rw [← Response.response,append_entry]
  have hs : Response.slice (appendAt d X) i j =
      if i = d ∧ j = d then Response.slice X () () else 0 := by
    funext ⟨x,y⟩
    by_cases h : i = d ∧ j = d <;> simp [Response.slice,append_entry,h]
  rw [hs]
  split
  · exact Response.response _ _ _ _ _ _ _
  · simp

theorem to_single [Nonempty D] (h : withRef D M c r k) : onStates M c r k false := by
  obtain ⟨d⟩ := ‹Nonempty D›
  intro X Y hx hy tx ty hr hk he
  have e : appendAt d X = appendAt d Y := by
    refine h _ _ (hx.mul_mul_conjTranspose_same _) (hy.mul_mul_conjTranspose_same _)
      ((append_trace d X).trans tx) ((append_trace d Y).trans ty)
      ((min_le_left _ _).trans ((rank_compression _ _).trans hr))
      ((min_le_left _ _).trans ((rank_compression _ _).trans hk)) ?_
    rw [append_view,append_view,append_normal,append_normal]
    exact congrArg (appendAt d) he
  ext ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩ : 1
  simpa only [append_entry,and_self,↓reduceIte] using
    congrArg (fun Z : Joint D => Z (x,d) (y,d)) e

/-- A single set of real sign tests works for all rank pairs and all finite
nonempty reference systems. The raw reference-free experiment adds the trace row. -/
theorem all_ranks.{u} (M : Finset H) (hm : Separates M) :
    ∃ (P : Finset H) (w : H → H → ℂ), ProfileFrame M P w ∧ P.card ≤ 19 ∧
      ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ r k : ℕ,
        (onStates M c r k true ↔ screen M P w c r k true) ∧
        (∀ (D : Type u) [Fintype D] [DecidableEq D] [Nonempty D],
          withRef D M c r k ↔ screen M P w c r k false) := by
  obtain ⟨P,w,hf,hp,_,_⟩ := Profiles.simultaneous_profiles M hm
  refine ⟨P,w,hf,hp,fun c hc hc1 r k =>
    ⟨states_iff hm hf hc hc1 true,fun D _ _ _ => ?_⟩⟩
  exact Iff.trans ⟨to_single,from_single hm hc hc1⟩ (states_iff hm hf hc hc1 false)

end AegisOmega.Transfer.RankScreen
