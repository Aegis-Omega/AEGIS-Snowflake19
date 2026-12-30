/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Reduced

/-! An exceptional set for one mask, independent of the input or reference.
The spectral test is on the linear map before conditioning. -/
@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset
set_option maxHeartbeats 450000
set_option maxRecDepth 22000

namespace Response
open Matrix Polynomial
open scoped ComplexOrder

theorem real_root (p : ℤ[X]) (c : ℝ) :
    (aeval (c:ℂ)) p = 0 ↔ (p.map (algebraMap ℤ ℝ)).eval c = 0 := by
  rw [eval_map,← aeval_def]
  change aeval (algebraMap ℝ ℂ c) p = 0 ↔ _
  rw [aeval_algebraMap_apply]
  exact map_eq_zero (algebraMap ℝ ℂ)

theorem nontrivial {v : L → H} (hd : (signs v).det ≠ 0) :
    (cert v).map (algebraMap ℤ ℝ) ≠ 0 := by
  intro h
  have he := congrArg (fun f : ℝ[X] => f.eval 1) h
  change Polynomial.eval (1:ℝ) ((cert v).map (algebraMap ℤ ℝ)) = Polynomial.eval 1 0 at he
  rw [eval_zero,eval_map,← map_one (algebraMap ℤ ℝ),eval₂_at_apply,at_one_int] at he
  have ht : ((signs v).det ^ 38 : ℤ) = 0 := (FaithfulSMul.algebraMap_injective ℤ ℝ) (he.trans (map_zero _).symm)
  exact (pow_ne_zero _ hd) ht

theorem exceptions {M : Finset H} (hm : Separates M) :
    ∃ S : Finset ℝ, S.card ≤ 42 ∧
      ∀ c : ℝ, c ∈ S ↔ 0 < c ∧ c < 1 ∧ (aeval (c:ℂ)) (test M) = 0 := by
  classical
  obtain ⟨v,hv,hi,hd⟩ := selected hm
  obtain ⟨q,hdeg,heq⟩ := reduce_minor v
  let p := q.map (algebraMap ℤ ℝ)
  have hp : p ≠ 0 := by
    intro h
    apply nontrivial hd
    rw [heq,Polynomial.map_mul,show q.map (algebraMap ℤ ℝ) = 0 from h,mul_zero]
  let R := p.roots.toFinset
  let bad (c : ℝ) := 0 < c ∧ c < 1 ∧ (aeval (c:ℂ)) (test M) = 0
  refine ⟨R.filter bad,(card_filter_le _ _).trans ?_,fun c => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans
      (natDegree_map_le.trans hdeg))
  rw [mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [Multiset.mem_toFinset,mem_roots hp]
  apply (real_root q c).mp
  by_contra hn
  have hz : (aeval (c:ℂ)) (cert v) ≠ 0 := by
    rw [heq,map_mul,map_pow,aeval_X]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h.1.ne')) hn
  exact (good_minor hv hi h.1.ne' hz) h.2.2

theorem generic {M : Finset H} (hm : Separates M) {c : ℝ}
    (hc : Transcendental ℤ c) :
    (aeval (c:ℂ)) (test M) ≠ 0 := by
  intro h
  have e := (real_root (test M) c).mp h
  rw [eval_map,← aeval_def] at e
  exact at_full hm (by rw [(transcendental_iff.mp hc) _ e,map_zero])

end Response
end AegisOmega.Transfer

