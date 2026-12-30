/- AEGIS Ω. Copyright 2026 AEGIS Ω contributors. Apache-2.0. -/
module

public import AegisTransfer.Rank.Inertia

/-! The threshold is unchanged by arbitrary finite reference systems. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer.Resonance.RankFive
open Matrix Contrast Finset
open scoped ComplexOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev Joint (D : Type*) := Matrix (L × D) (L × D) ℂ

def part (X : Joint D) (i j : D) : Matrix L L ℂ := Matrix.of fun x y => X (x,i) (y,j)

def observe (X : Joint D) := reading true lost X (1/3)

theorem invisible_part {X Y : Joint D} (h : observe X = observe Y) (i j : D) :
    quiet (part (X-Y) i j) := by
  have hsub : Response.slice X i j - Response.slice Y i j =
      fun p => part (X-Y) i j p.1 p.2 := rfl
  unfold quiet
  rw [← hsub,Matrix.mulVec_sub]
  funext ⟨s,t⟩
  unfold observe at h
  rw [Pi.sub_apply,Response.response,Response.response,h,sub_self,Pi.zero_apply]

/-- The kernel calculation includes off-diagonal reference blocks. -/
theorem all_parts {X Y : Joint D} (h : observe X = observe Y) :
    ∃ U : Matrix D D ℂ, ∀ x y i j,
      (X - Y) (x,i) (y,j) = U i j * G x y := by
  refine ⟨Matrix.of fun i j => inBasis (part (X-Y) i j) 10 10 / 32, ?_⟩
  intro x y i j
  exact congrArg (fun Z : Matrix L L ℂ => Z x y) (line (invisible_part h i j))

theorem mass_preserved {X Y : Joint D} (h : observe X = observe Y) :
    X.trace = Y.trace := by
  obtain ⟨U,hU⟩ := all_parts h
  apply sub_eq_zero.mp
  rw [← Matrix.trace_sub]
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,hU]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum]
  exact mul_eq_zero_of_right _ traceless

def restrictor (v : D → ℂ) : Matrix L (L × D) ℂ :=
  Matrix.of fun x p => if p.1 = x then v p.2 else 0

def compress (v : D → ℂ) (X : Joint D) :=
  restrictor v * X * (restrictor v)ᴴ

omit [DecidableEq D] in
theorem compress_apply (v : D → ℂ) (X : Joint D) (x y : L) :
    compress v X x y = ∑ i, ∑ j, v i * X (x,i) (y,j) * star (v j) := by
  simp only [compress,restrictor,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Fintype.sum_prod_type,
    ite_mul,apply_ite star,star_zero,mul_ite,mul_zero,zero_mul,sum_ite_irrel,sum_const_zero,
    sum_ite_eq',mem_univ,↓reduceIte,Finset.sum_mul]
  rw [sum_comm]

theorem compress_quiet {X Y : Joint D} (h : observe X = observe Y) (v : D → ℂ) :
    quiet (compress v X - compress v Y) := by
  obtain ⟨U,hU⟩ := all_parts h
  refine (kernel_iff _).mpr ⟨∑ i, ∑ j, v i * U i j * star (v j),?_⟩
  have hs : compress v X - compress v Y = compress v (X-Y) := by
    simp [compress,Matrix.mul_sub,Matrix.sub_mul]
  rw [hs]
  ext x y : 1
  simp only [compress_apply,hU,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def vector (a b : D) (z : ℂ) (k : D) :=
    (if k = a then 1 else 0) + (if k = b then z else 0)

theorem polar (X : Joint D) (x y : L) (a b : D) (z : ℂ) :
    compress (vector a b z) X x y =
      (X (x,a) (y,a) + X (x,a) (y,b) * star z) +
      (z * X (x,b) (y,a) + z * X (x,b) (y,b) * star z) := by
  have inner (i : D) :
      (∑ j, vector a b z i * X (x,i) (y,j) * star (vector a b z j)) =
        vector a b z i * X (x,i) (y,a) + vector a b z i * X (x,i) (y,b) * star z := by
    simp [vector,apply_ite star,mul_ite,mul_add,Finset.sum_add_distrib]
  rw [compress_apply]
  simp only [inner,Finset.sum_add_distrib]
  simp [vector,add_mul,ite_mul,Finset.sum_add_distrib]
  ring


theorem ext_compress {X Y : Joint D} (h : ∀ v : D → ℂ, compress v X = compress v Y) : X = Y := by
  ext ⟨x,a⟩ ⟨y,b⟩ : 1
  have hv (i j : D) (z : ℂ) := congrArg (fun B : Matrix L L ℂ => B x y) (h (vector i j z))
  simp only [polar] at hv
  have ha := hv a a 0
  have hb := hv b b 0
  have hu := hv a b 1
  have hi := hv a b Complex.I
  simp only [star_zero,mul_zero,zero_mul,add_zero,star_one,mul_one,one_mul,Complex.star_def,
    Complex.conj_I] at ha hb hu hi
  rw [ha,hb] at hu hi
  have h₁ : X (x,a) (y,b) + X (x,b) (y,a) = Y (x,a) (y,b) + Y (x,b) (y,a) := by
    linear_combination hu
  have h₂ : X (x,a) (y,b) - X (x,b) (y,a) = Y (x,a) (y,b) - Y (x,b) (y,a) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -hi
  linear_combination (h₁ + h₂) / 2

theorem raw_unique {X Y : Joint D} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hr : X.rank ≤ 4) (h : observe X = observe Y) : X = Y := by
  apply ext_compress
  intro v
  exact unique (hx.mul_mul_conjTranspose_same _) (hy.mul_mul_conjTranspose_same _)
    (compress_quiet h v) ((rank_compression _ X).trans hr)

theorem same_normalization {X Y : Joint D} (hx : X.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) :
    normalized (observe X) = normalized (observe Y) ↔ observe X = observe Y := by
  refine ⟨fun h => ?_, congrArg normalized⟩
  let a := (observe X).trace⁻¹
  let b := (observe Y).trace⁻¹
  have ha : a ≠ 0 := inv_ne_zero (survives separates _ hx tx (by norm_num) (by norm_num))
  have he : observe (a • X) = observe (b • Y) := by
    unfold observe reading
    rw [receive_scale,receive_scale]
    exact h
  have ht := mass_preserved he
  rw [Matrix.trace_smul,Matrix.trace_smul,tx,ty,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at ht
  change a • observe X = b • observe Y at h
  rw [← ht] at h
  exact smul_right_injective _ ha h

theorem normalized_unique {X Y : Joint D} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hr : X.rank ≤ 4)
    (h : normalized (observe X) = normalized (observe Y)) : X = Y :=
  raw_unique hx hy hr ((same_normalization hx tx ty).mp h)

end AegisOmega.Transfer.Resonance.RankFive
