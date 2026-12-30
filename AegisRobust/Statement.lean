/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import Mathlib

/-!
# AEGIS Ω — Robust Prime-Weighted Representations in Arithmetic and Walsh Coordinates

The five statements are at the end of Challenge. The common definitions are reproduced
verbatim in AegisRobust/Statement.lean. The only import of this file is Mathlib.
The 64 Walsh readings are normalized linear images of the same 64 arithmetic readings.
Deletion counts use the full prime window, before any thinning. The two eventual
quantifiers in OnOneCell allow the threshold for U to depend on r.
-/

@[expose] public section
noncomputable section
open Finset Filter

namespace AegisOmega.TwistBox
open scoped ArithmeticFunction.Moebius

def mob (c : ℕ → ℂ) (n : ℕ) : ℂ := c n * μ n

end AegisOmega.TwistBox

namespace AegisOmega.GqAnalytic
open Complex DirichletCharacter ArithmeticFunction
variable {N : ℕ} [NeZero N]

def entL (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ N else LFunction χ

def chiK (d : ℕ) [Fact d.Prime] : DirichletCharacter ℤ d := quadraticChar (ZMod d)

instance instNeZeroNatHMulOfFactPrime_aegisGqAnalyticV1 (q d : ℕ) [NeZero q] [Fact d.Prime] : NeZero (q * d) :=
  ⟨mul_ne_zero (NeZero.ne q) (Fact.out : d.Prime).ne_zero⟩

def quadTwist {q : ℕ} (ψ : DirichletCharacter ℂ q) (d : ℕ) [Fact d.Prime] :
    DirichletCharacter ℂ (q * d) :=
  ψ.changeLevel ⟨d, rfl⟩ * .changeLevel (by simp) ((chiK d).ringHomComp (algebraMap ℤ ℂ))

def Gq (d q : ℕ) [Fact d.Prime] [NeZero q] (s : ℂ) : ℂ :=
  (∑ ψ : DirichletCharacter ℂ q,
    (logDeriv (entL (quadTwist ψ d)) s - logDeriv (entL ψ) s) - 1) / (Nat.totient q : ℂ)

variable (d : ℕ) [Fact d.Prime]

def lamK (q : ℕ) (n : ℕ) : ℝ :=
  vonMangoldt.residueClass (1 : ZMod q) n * (1 - (chiK d n : ℝ))

def lamSum (q r : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, lamK d q n / n * (n:ℝ) ^ r) / y ^ r

def primeRem (q : ℕ) [NeZero q] (x : ℝ) : ℝ :=
  lamSum d q 0 x - lamSum d q 1 x - Real.log x / Nat.totient q - (Gq d q 1).re

end AegisOmega.GqAnalytic

namespace AegisOmega.DiscreteZL

def pref (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Ioc 0 n, f i

namespace Lift
open AegisOmega.GqAnalytic

def harmonicMass (a : ℕ → ℝ) := pref (fun n => a n / n)

def slope (a : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else harmonicMass a n - c

def area (a : ℕ → ℝ) (c : ℝ) := pref (slope a c)

def density (q : ℕ) : ℝ := (q.totient : ℝ)⁻¹

variable (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]

def flow (n : ℕ) : ℝ := if n = 0 then 0 else lamK d q n - density q

def offset : ℝ := (Gq d q 1).re + density q * (1 - Real.eulerMascheroniConstant)

def volume := area (flow d q) (offset d q)

def twistFree (s : ℂ) : Prop :=
  ∀ ψ : DirichletCharacter ℂ q, entL (quadTwist ψ d) s ≠ 0

end Lift
end AegisOmega.DiscreteZL

namespace CleanRH.BaguaH64V1

def popc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + popc k (n / 2)

def odd (a s : ℕ) : Bool := popc 6 (Nat.land a s) % 2 == 1

end CleanRH.BaguaH64V1

namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic DiscreteZL DiscreteZL.Lift TwistBox ArithmeticFunction
open scoped NumberTheorySymbols Complex
variable {ι : Type*} {m : ℕ}

/- Quadratic symbols and packets. Indices in the same odd square class are added first. -/

def symbol (p n : ℕ) : ℝ :=
  if hp : p.Prime then (letI : Fact p.Prime := ⟨hp⟩; (legendreSym p n:ℝ)) else 0

def rows (J : Finset ι) (P : Finset ℕ) (a : ι → ℕ → ℂ) (d : ℕ) : ℝ :=
  ∑ j ∈ J, ‖∑ p ∈ P, a j p * (symbol d p : ℂ)‖^2

def trace (J : Finset ι) (P : Finset ℕ) (a : ι → ℕ → ℂ) : ℝ :=
  ∑ j ∈ J, ∑ p ∈ P, ‖a j p‖^2

lemma exists_core_pair (n : ℕ) :
    ∃ b r : ℕ, ordCompl[2] n = r ^ 2 * b ∧ Squarefree b := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, 0, by simp, squarefree_one⟩
  obtain ⟨b, r, _, _, he, hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.ordCompl_pos 2 hn)
  exact ⟨b, r, he.symm, hs⟩

def oddCore (n : ℕ) : ℕ := (exists_core_pair n).choose

def coRoot (n : ℕ) : ℕ := (exists_core_pair n).choose_spec.choose

def labels (P : Finset ℕ) := P.image oddCore

def packets {ι : Type*} (P : Finset ℕ) (a : ι → ℕ → ℂ) (i : ι) (b : ℕ) : ℂ :=
  ∑ n ∈ P.filter (fun m => oddCore m = b), a i n

def packetSupport (P : Finset ℕ) (U : ℕ) : Prop :=
  ∀ n ∈ P, 0 < n ∧ oddCore n ≤ U ∧ coRoot n ≤ U

def packetMass (I : Finset ι) (P : Finset ℕ) (a : ι → ℕ → ℂ) : ℝ :=
  trace I (labels P) (packets P a)

/- The prime window and the simultaneous analytic controls retained in the pool. -/

def allBelow (Q : ℕ) (β H : ℝ) (d : ℕ) [Fact d.Prime] : Prop :=
  ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ s : ℂ, β ≤ s.re → |s.im| ≤ H → twistFree d q s

def multiLevel (Q : ℕ) (ε β H : ℝ) (U d : ℕ) : Prop :=
  ∃ _ : Fact d.Prime, U < d ∧ (d:ℝ) ≤ (U:ℝ)^(2+ε) ∧ d%18480 = 9239 ∧
    allBelow Q β H d

def primesTo (U : ℕ) (X : ℝ) : Finset ℕ :=
  (Ioc U ⌊X⌋₊).filter fun d => d.Prime ∧ d % 18480 = 9239

def RowMean (U : ℕ) (D : Finset ℕ) (C : ℝ) : Prop :=
  ∀ (I : Finset Unit) (P : Finset ℕ) (a : Unit → ℕ → ℂ),
    packetSupport P U →
    ∑ d ∈ D, rows I P a d ≤ D.card * (C * packetMass I P a)

def fullWindow (ε : ℝ) (U : ℕ) : Finset ℕ :=
  primesTo U ((U:ℝ)^(2+ε))

def seriesTerm (c : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ := c n / (n:ℂ)^s

def twistPoly (P : Finset ℕ) (c : ℕ → ℂ) (d : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ P, seriesTerm c s n * (symbol d n : ℂ)

section
variable {q : ℕ} [NeZero q]

def twL (χ : DirichletCharacter ℂ q) (d : ℕ) (s : ℂ) : ℂ :=
  if h : d.Prime then
    let _ : Fact d.Prime := ⟨h⟩
    (quadTwist χ d).LFunction s
  else 0

def short (c : ℕ → ℂ) (U d : ℕ) : ℂ → ℂ := twistPoly (Ioc 0 U) c d

def direct (χ : DirichletCharacter ℂ q) (U d : ℕ) : ℂ → ℂ := short (χ ·) U d

def inverseSum (χ : DirichletCharacter ℂ q) (U d : ℕ) : ℂ → ℂ :=
  short (mob (χ ·)) U d

def weightedShort (χ : DirichletCharacter ℂ q) (w : ℕ → ℝ) (U d : ℕ) : ℂ → ℂ :=
  short (fun n => χ n * (w n : ℂ)) U d

def primePoly (χ : DirichletCharacter ℂ q) (U d : ℕ) : ℂ → ℂ :=
  weightedShort χ Λ U d

structure Tracks (χ : DirichletCharacter ℂ q) (α : ℝ) (U d : ℕ) (s : ℂ) (B : ℝ) : Prop where
  upper : ‖twL χ d s‖ ≤ B
  lower : 1 ≤ B * ‖twL χ d s‖
  approx_L : (U:ℝ)^α * ‖twL χ d s - direct χ U d s‖ ≤ B
  approx_inv : (U:ℝ)^α * ‖(twL χ d s)⁻¹ - inverseSum χ U d s‖ ≤ B
  prime : ‖primePoly χ U d s‖ ≤ B
  approx_log : (U:ℝ)^α * ‖logDeriv (twL χ d) s + primePoly χ U d s‖ ≤ B
  reject_plus : 3/2 ≤ ‖1 + twL χ d s * inverseSum χ U d s‖

end

def baseG (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  (-(∑ ψ : DirichletCharacter ℂ q, logDeriv (entL ψ) s) - 1) / (q.totient : ℂ)

def primeClass (q : ℕ) (n : ℕ) : ℝ := vonMangoldt.residueClass (1 : ZMod q) n

def signedClass (d : ℕ) [Fact d.Prime] (q : ℕ) (n : ℕ) : ℝ :=
  primeClass q n - lamK d q n

def classPoly (d : ℕ) [Fact d.Prime] (q k : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Ioc 0 k, (signedClass d q n : ℂ) / (n:ℂ)^s

def residualG (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (k : ℕ) (s : ℂ) : ℂ :=
  Gq d q s - baseG q s + classPoly d q k s

def baseFlow (q : ℕ) (n : ℕ) : ℝ := if n = 0 then 0 else primeClass q n - density q

def baseOffset (q : ℕ) [NeZero q] : ℝ :=
  (baseG q 1).re + density q * (1 - Real.eulerMascheroniConstant)

def baseVolume (q : ℕ) [NeZero q] : ℕ → ℝ := area (baseFlow q) (baseOffset q)

def stepGap (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (k : ℕ) :=
  slope (flow d q) (offset d q) k - slope (baseFlow q) (baseOffset q) k

def variationGap (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (β : ℝ) (n : ℕ) :=
  ∑ k ∈ Ioc 0 n, (k:ℝ)^(-β) * |stepGap d q k|

def rieszCut (a : ℕ → ℝ) (x : ℝ) :=
  harmonicMass a ⌊x⌋₊ - pref a ⌊x⌋₊ / x

def baseRem (q : ℕ) [NeZero q] (x : ℝ) : ℝ :=
  rieszCut (primeClass q) x - Real.log x / q.totient - (baseG q 1).re

structure AtLevel (q : ℕ) [NeZero q] (K : Set ℂ) (β γ : ℝ)
    (U d : ℕ) [Fact d.Prime] (B V : ℝ) : Prop where
  tracks : ∀ χ : DirichletCharacter ℂ q, ∀ s ∈ K, Tracks χ γ U d s B
  noZeros : ∀ s ∈ K, twistFree d q s
  sharp : ∀ s ∈ K, (U:ℝ)^γ * ‖Gq d q s - baseG q s + classPoly d q U s‖ ≤ B
  centre : ‖Gq d q 1 - baseG q 1‖ ≤ 2*B
  variation : variationGap d q β U ≤ V
  prefixBound : ∀ n ≤ U, |DiscreteZL.Lift.volume d q n - baseVolume q n| ≤ V * (n:ℝ)^β
  continuousBound : ∀ x : ℝ, 1 ≤ x → x ≤ (U:ℝ)+1 →
    |x * (primeRem d q x - baseRem q x)| ≤ V*x^β + 2*B

structure Endpoint (q : ℕ) [NeZero q] (U d : ℕ) [Fact d.Prime] (A : ℝ) : Prop where
  realBound : ∀ x : ℝ, 1 ≤ x → x ≤ (U:ℝ)+1 →
    |x * (primeRem d q x - baseRem q x)| ≤ A * (1 + Real.log U) * Real.sqrt x
  prefixBound : ∀ n ≤ U, |DiscreteZL.Lift.volume d q n - baseVolume q n| ≤
    A * (1 + Real.log U) * Real.sqrt n

def box (σ H : ℝ) := Set.Icc σ (1:ℝ) ×ℂ Set.Icc (-H) H

def depths (U : ℕ) := Nat.log 2 U + 1

def bandNo (n : ℕ) := Nat.log 2 (depths n)

def localLog (n : ℕ) : ℝ := ((bandNo n:ℝ)+2)*(1+Real.log n)^2

def hardScale (U n : ℕ) :=
  min ((1 + Real.log U)^2) (9 * localLog n) * Real.sqrt n

structure Raw (q U d : ℕ) [Fact d.Prime] (A : ℝ) : Prop where
  character : ∀ (χ : DirichletCharacter ℂ q) (n : ℕ), n ≤ U →
    ‖∑ i ∈ Ioc 0 n, χ i * (Λ i : ℂ) * (legendreSym d i : ℂ)‖ ≤ A * hardScale U n
  powers : ∀ (a : ZMod q) (n : ℕ), n ≤ U →
    |∑ i ∈ Ioc 0 n, vonMangoldt.residueClass a i * (legendreSym d i : ℝ)| ≤ A * hardScale U n
  primes : ∀ (a : ZMod q) (n : ℕ), n ≤ U →
    |∑ p ∈ (Ioc 0 n).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a),
      Real.log p * (legendreSym d p : ℝ)| ≤ A * hardScale U n

structure Pool (ε δ : ℝ) (U : ℕ) (S : Finset ℕ) (L W : ℝ) : Prop where
  live : S.Nonempty
  inside : S ⊆ fullWindow ε U
  fraction : (1-δ) * (fullWindow ε U).card ≤ (S.card:ℝ)
  supply : (U:ℝ)^(2+ε) ≤ S.card * (L * Real.log U)
  average : RowMean U S W

def Inputs (ε σ H β γ : ℝ) (Q U : ℕ) (S : Finset ℕ) (A B V Z : ℝ) : Prop :=
  ∀ d ∈ S, multiLevel Q ε σ H U d ∧
    ∀ [Fact d.Prime], ∀ (q : ℕ) [NeZero q], q ≤ Q →
      AtLevel q (box σ H) β γ U d B V ∧ Endpoint q U d A ∧ Raw q U d Z

def clockLog (k : ℕ) := 4 + Real.log k

def localScale (X : ℕ) := X * clockLog (X+2)

def slopeVariation (d q : ℕ) [Fact d.Prime] [NeZero q] (X : ℕ) :=
  ∑ k ∈ range (X+1), |(residualG d q k 1).re|

def measuredVariation (d q : ℕ) [NeZero q] (X : ℕ) : ℝ :=
  if h : d.Prime then @slopeVariation d q ⟨h⟩ _ X else 0

def VarianceBound (Q U : ℕ) (S : Finset ℕ) (C : ℝ) : Prop :=
  ∀ q : ℕ, ∀ [NeZero q], q ≤ Q → ∀ X : ℕ, X ≤ U →
    ∑ d ∈ S, (measuredVariation d q X)^2 ≤ S.card * (C * localScale (X+1))

def DensePart (δ : ℝ) (S P : Finset ℕ) : Prop :=
  S ⊆ P ∧ (1-δ)*P.card ≤ (S.card:ℝ)

def gauge (x : ℝ) :=
  Real.sqrt x * (4+Real.log x) * ((bandNo ⌊x⌋₊:ℝ)+2)

structure Focus (q U X d : ℕ) [NeZero q] [Fact d.Prime] (R : ℝ) : Prop where
  blockBound : slopeVariation d q X ≤ Real.sqrt (R * localScale (X+1))
  allCuts : ∀ n : ℕ, 1 ≤ n → n ≤ U → slopeVariation d q n ≤ Real.sqrt (18*R) * gauge n
  shortReal : ∀ x : ℝ, 1 ≤ x → x ≤ (X:ℝ)+1 →
    |x * (primeRem d q x - baseRem q x)| ≤ Real.sqrt (R * localScale (X+1))
  shortVolume : ∀ n : ℕ, n ≤ X →
    |DiscreteZL.Lift.volume d q n - baseVolume q n| ≤ Real.sqrt (R * localScale (X+1))
  allReal : ∀ x : ℝ, 1 ≤ x → x ≤ (U:ℝ)+1 →
    |x * (primeRem d q x - baseRem q x)| ≤ Real.sqrt (18*R) * gauge x
  allVolume : ∀ n : ℕ, 1 ≤ n → n ≤ U →
    |DiscreteZL.Lift.volume d q n - baseVolume q n| ≤ Real.sqrt (18*R) * gauge n

/- Either integer or real readings may be selected for each prime and coordinate. -/

def volMove (d q : ℕ) [Fact d.Prime] [NeZero q] (n : ℕ) :=
  DiscreteZL.Lift.volume d q n - baseVolume q n

def realMove (d q : ℕ) [Fact d.Prime] [NeZero q] (x : ℝ) :=
  x * (primeRem d q x - baseRem q x)

def meshScale (q X : ℕ) : ℝ :=
  Real.sqrt ((q.totient:ℝ)⁻¹ * X * Real.log X)

def CellPick (r : ℕ) :=
  {n : ℕ // r^4 ≤ n ∧ n ≤ (r+1)^4} ⊕
  {x : ℝ // (↑(r^4:ℕ):ℝ) ≤ x ∧ x ≤ (↑((r+1)^4:ℕ):ℝ)+1}

def cellValue (d q r : ℕ) [Fact d.Prime] [NeZero q] (p : CellPick r) : ℝ :=
  Sum.elim (fun n => volMove d q n.1) (fun x => realMove d q x.1) p

def bits6 (a : Fin 64) (i : Fin 6) := a.val.testBit i.val

def baguaValue (s a : Fin 64) : ℝ := if CleanRH.BaguaH64V1.odd a.val s.val then -1 else 1

def evenLevel (q : ℕ) : ℕ := Nat.lcm 2 q

def SeparatesLevels (l : ι → ℕ) : Prop := Function.Injective fun i => evenLevel (l i)

def OnOneCell (ε : ℝ) (l : Fin m → ℕ) (G : ℝ → ℕ → ℕ → Finset ℕ → Prop) : Prop :=
  ∃ c δ C L W : ℝ, 0 < c ∧ c < 1/64 ∧ 0 < δ ∧ δ < 1 ∧ 0 < C ∧ 0 < L ∧ 0 < W ∧
    ∀ Q : ℕ, (∀ i, l i ≤ Q) → ∃ T R : ℝ, 0 < T ∧ 0 ≤ R ∧
    ∀ σ H β γ : ℝ, σ ≤ 1 → 0 ≤ H → 1/2 < β → 0 < γ → γ < σ-1/2 →
    ∃ A B V Z : ℝ, 0 < A ∧ 0 < B ∧ 0 ≤ V ∧ 0 ≤ Z ∧
    ∀ᶠ r : ℕ in atTop, ∀ᶠ U : ℕ in atTop,
    ∀ (ι : Type*) (J : Finset ι) (P : Finset ℕ) (a : ι → ℕ → ℂ), packetSupport P U →
    ∀ N : ℕ, 1 ≤ N → N ≤ U →
      ∃ S : Finset ℕ, Pool ε (δ/2) U S L W ∧ Inputs ε σ H β γ Q U S A B V Z ∧
        VarianceBound Q U S T ∧ (∀ d ∈ S, rows J P a d ≤ C * packetMass J P a) ∧
        (∀ d ∈ S, ∀ [Fact d.Prime], ∀ q : ℕ, ∀ [NeZero q], q ≤ Q → Focus q U N d R) ∧
        G c r U S

/- Divisor levels, the Walsh transform, and the two sharp norms. -/
set_option maxRecDepth 6000

def baguaLevel (a : Fin 64) : ℕ :=
  2 * (if bits6 a 0 then 2 else 1) * (if bits6 a 1 then 4 else 1) *
  (if bits6 a 2 then 3 else 1) * (if bits6 a 3 then 5 else 1) *
  (if bits6 a 4 then 7 else 1) * (if bits6 a 5 then 11 else 1)

def levelNumber (q : ℕ) : ℕ :=
  (if 16 ∣ q ∨ (4 ∣ q ∧ ¬8 ∣ q) then 1 else 0) + (if 8 ∣ q then 2 else 0) +
  (if 3 ∣ q then 4 else 0) + (if 5 ∣ q then 8 else 0) +
  (if 7 ∣ q then 16 else 0) + (if 11 ∣ q then 32 else 0)

theorem level_key : ∀ a : Fin 64, 2 ∣ baguaLevel a ∧ baguaLevel a ∣ 18480 ∧
    levelNumber (baguaLevel a) = a.val := by
  decide

instance baguaLevel_ne (i : Fin 64) : NeZero (baguaLevel i) :=
  ⟨ne_of_gt (Nat.pos_of_dvd_of_pos (level_key i).2.1 (by decide))⟩

def baguaAverage (x : Fin 64 → ℝ) (s : Fin 64) :=
  (∑ i, baguaValue s i * x i)/64

def rowSize (w : Fin m → ℝ) := ∑ i, |w i|

def liftCoeff (l : Fin m → ℕ) (w : Fin m → ℝ) (j : Fin m) :=
  ∑ i, if evenLevel (l i) ∣ evenLevel (l j) then w i else 0

def RowTax (l : Fin m → ℕ) (A : ℝ) :=
  ∀ w : Fin m → ℝ, ∃ j, rowSize w ≤ A * |liftCoeff l w j|

def levelGram (l : Fin m → ℕ) (i j : Fin m) : ℝ :=
  1 / ((Nat.lcm (evenLevel (l i)) (evenLevel (l j))).totient:ℝ)

def rowForm (Γ : Fin m → Fin m → ℝ) (w : Fin m → ℝ) :=
  ∑ i, ∑ j, w i * w j * Γ i j

/- A common pool is fixed before erasure. The weights may depend on the anchor and target. -/

def observed (l : Fin m → ℕ) [∀ i, NeZero (l i)]
    (w : Fin m → ℝ) (d r : ℕ) [Fact d.Prime] (p : Fin m → CellPick r) :=
  ∑ i, w i * cellValue d (l i) r (p i)

def RowWins (ε c : ℝ) (l : Fin m → ℕ) [∀ i, NeZero (l i)]
    (r U : ℕ) (S : Finset ℕ) (a : (Fin m → ℝ) → ℝ) :=
  ∀ w : Fin m → ℝ, w ≠ 0 →
    ∃ E : Finset ℕ, E ⊆ S ∧ c * (fullWindow ε U).card < (E.card:ℝ) ∧
      ∀ d ∈ E, ∀ [Fact d.Prime], ∀ p : Fin m → CellPick r,
        a w * meshScale 1 (r^4) ≤ observed l w d r p

def FitsReadings (l : Fin m → ℕ) [∀ i, NeZero (l i)] (S : Finset ℕ)
    (r : ℕ) (x : ℕ → Fin m → ℝ) (e : ℝ) :=
  ∀ d ∈ S, ∀ [Fact d.Prime], ∀ i, ∃ p : CellPick r, |x d i - cellValue d (l i) r p| ≤ e

def PositiveMix (S : Finset ℕ) (x : ℕ → Fin m → ℝ) (y : Fin m → ℝ) :=
  ∃ (n : ℕ) (d : Fin n → ℕ) (p : Fin n → ℝ),
    0 < n ∧ n ≤ m+1 ∧ Function.Injective d ∧ (∀ i, d i ∈ S) ∧ (∀ i, 0 < p i) ∧
    ∑ i, p i = 1 ∧ ∑ i, p i • x (d i) = y

def Resilient (ε c t : ℝ) (l : Fin m → ℕ) [∀ i, NeZero (l i)]
    (r U : ℕ) (S : Finset ℕ) : Prop :=
  ∀ F : Finset ℕ, (F.card:ℝ) ≤ c*(fullWindow ε U).card →
  ∀ (x : ℕ → Fin m → ℝ) (e : ℝ), 0 ≤ e → FitsReadings l (S \ F) r x e →
  ∀ y : Fin m → ℝ, (∀ i, |y i|+e ≤ t*meshScale 1 (r^4)) → PositiveMix (S \ F) x y

def actualRead (l : Fin m → ℕ) [∀ i, NeZero (l i)] (r : ℕ)
    (p : ℕ → Fin m → CellPick r) (d : ℕ) (i : Fin m) : ℝ :=
  if h : d.Prime then
    let _ : Fact d.Prime := ⟨h⟩
    cellValue d (l i) r (p d i)
  else 0

def CappedMix (S : Finset ℕ) (k : ℕ) (x : ℕ → Fin m → ℝ) (y : Fin m → ℝ) :=
  ∃ p : ℕ → ℝ, (∀ d, 0 ≤ p d ∧ p d ≤ (k:ℝ)⁻¹) ∧ (∀ d ∉ S, p d = 0) ∧
    ∑ d ∈ S, p d = 1 ∧ ∑ d ∈ S, p d • x d = y

def Dispersed (ε c t : ℝ) (l : Fin m → ℕ) [∀ i, NeZero (l i)]
    (r U : ℕ) (S : Finset ℕ) : Prop :=
  ∀ (F : Finset ℕ) (k : ℕ), (F.card:ℝ) + k ≤ c*(fullWindow ε U).card →
  ∀ (x : ℕ → Fin m → ℝ) (e : ℝ), 0 ≤ e → FitsReadings l (S \ F) r x e →
  ∀ y : Fin m → ℝ, (∀ i, |y i|+e ≤ t*meshScale 1 (r^4)) →
    PositiveMix (S \ F) x y ∧ CappedMix (S \ F) (k+1) x y

def witnessCount (ε : ℝ) (U : ℕ) := ⌊(49/100:ℝ)*(fullWindow ε U).card⌋₊+1

def Controlled (r : ℕ) (η : ℝ) (S : Finset ℕ) : Prop :=
  ∀ d ∈ S, ∀ [Fact d.Prime], ∀ (i : Fin 64) (p p' : CellPick r),
    |cellValue d (baguaLevel i) r p - cellValue d (baguaLevel i) r p'| ≤
      η * meshScale 1 (r^4)

def bary (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ → Fin m → ℝ) := ∑ d ∈ S, a d • x d

def TracksAverage (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ → Fin 64 → ℝ)
    (y : Fin 64 → ℝ) (b : ℝ) :=
  (∀ i, |bary S a x i - y i| ≤ b) ∧
  (∀ s, |bary S a (fun d => baguaAverage (x d)) s - baguaAverage y s| ≤ b)

def FixedAverages (ε t : ℝ) (r U : ℕ) (T : Finset ℕ) : Prop :=
  ∀ F : Finset ℕ, F.card < witnessCount ε U →
  ∀ p₀ : ℕ → Fin 64 → CellPick r,
  ∀ y : Fin 64 → ℝ, (∀ i, |y i| ≤ 1/7100000 * meshScale 1 (r^4)) →
    ∃ a : ℕ → ℝ, (∀ d, 0 ≤ a d ∧ a d ≤ (↑(witnessCount ε U - F.card):ℝ)⁻¹) ∧
      (∀ d ∉ T \ F, a d = 0) ∧ (∑ d ∈ T \ F, a d) = 1 ∧
      bary (T \ F) a (actualRead baguaLevel r p₀) = y ∧
      bary (T \ F) a (fun d => baguaAverage (actualRead baguaLevel r p₀ d)) = baguaAverage y ∧
      ∀ p : ℕ → Fin 64 → CellPick r,
        TracksAverage (T \ F) a (actualRead baguaLevel r p) y (t * meshScale 1 (r^4))

end AegisOmega.KernelMean.Packet.Dyadic
end
