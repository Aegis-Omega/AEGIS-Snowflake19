/- AEGIS Ω. Licensed under the Apache License, Version 2.0. -/
module

public import AegisTransfer.Patterns.Four

@[expose] public section
noncomputable section
namespace AegisOmega.Transfer
open Finset Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

/-- Four-point subsets of the nineteen frequencies with vanishing xor.
The two directions are fixed by the first three labels. -/
abbrev Index71 := Fin 71
def quartet (i : Index71) : L × L × L × L :=
  ([(0,1,3,17), (0,1,8,9), (0,1,12,13), (0,2,3,15),
    (0,2,5,7), (0,2,10,14), (0,2,16,18), (0,3,5,8),
    (0,3,13,14), (0,4,6,9), (0,4,11,12), (0,4,16,17),
    (0,5,6,16), (0,5,9,17), (0,6,7,18), (0,7,8,15),
    (0,10,11,18), (0,10,13,15), (0,11,14,16), (0,12,14,17),
    (1,2,15,17), (1,3,4,16), (1,3,5,9), (1,3,12,14),
    (1,4,6,8), (1,4,11,13), (1,4,15,18), (1,5,8,17),
    (1,7,9,15), (1,10,12,15), (1,13,14,17), (2,3,7,8),
    (2,3,10,13), (2,4,17,18), (2,5,6,18), (2,5,8,15),
    (2,6,7,16), (2,7,9,17), (2,10,11,16), (2,10,12,17),
    (2,11,14,18), (2,13,14,15), (3,5,7,15), (3,6,8,16),
    (3,8,9,17), (3,10,14,15), (3,11,13,16), (3,12,13,17),
    (3,15,16,18), (4,5,6,17), (4,5,9,16), (4,7,9,18),
    (4,10,12,18), (4,11,14,17), (4,12,14,16), (5,6,11,14),
    (5,7,10,14), (5,7,16,18), (5,8,13,14), (5,9,12,14),
    (6,7,10,11), (6,8,11,13), (6,8,15,18), (6,9,11,12),
    (6,9,16,17), (7,8,10,13), (7,9,10,12), (8,9,12,13),
    (10,14,16,18), (11,12,16,17), (11,13,15,18)] : List (L × L × L × L)).getD i.val (0,0,0,0)

def entries (i : Index71) : Finset L :=
  {(quartet i).1,(quartet i).2.1,(quartet i).2.2.1,(quartet i).2.2.2}

def inverseTag (t : H) : ℕ :=
  ([0, 5, 3, 8, 17, 9, 1, 19, 14, 19, 13, 19, 12, 19, 19, 19,
    16, 6, 19, 19, 4, 19, 19, 19, 11, 19, 19, 19, 19, 19, 19, 19,
    2, 7, 15, 19, 19, 19, 19, 19, 10, 19, 19, 19, 19, 19, 19, 19,
    18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19] : List ℕ).getD t.val 19

theorem tag_thin : ∀ x : L, inverseTag (thin x) = x.val := by decide

def fourth (x y z : L) := inverseTag (mix (mix (thin x) (thin y)) (thin z))

theorem checked_quartets : ∀ k : Index71, (entries k).card = 4 ∧
    let (x,y,z,w) := quartet k
    mix (thin x) (thin y) = mix (thin z) (thin w) := by decide

/-- Untrusted lookup hint. Only the subsequent exhaustive equality matters.
Each possible four-set indexes a slot via its sum of powers of 25 modulo 331. -/
def slot (x y z : L) : Index71 :=
  let index := (25^x.val + 25^y.val + 25^z.val + 25^fourth x y z) % 331
  ⟨((2434289197717682789630530129039668723815173311497483159804357721594995018799278166948839289336768501042278023352959530372330014712922983618907766383367993466869498510207468205185738078547908826455559647344357236565198285324799621555163767209017839217524618091826835211523644928854907738560866364531492884437369086703018713454976092253279342077467099019484016684109331827766671538302676506247919021266877732202535578402421249232717913417624911550171986036714846761502085662064150822498518520434415293912496292313517377789166188864424115369890969274555400175579657877791669251170836476373255287116756390068610114726583980040334072265597528500835504671559191072197206509254656000 : ℕ) >>> (7 * index)) % 128 % 71, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 4000000 in
theorem triples_covered : ∀ x y z : L, x ≠ y → x ≠ z → y ≠ z →
    fourth x y z < 19 →
    ({x,y,z,(↑(fourth x y z) : L)} : Finset L) = entries (slot x y z) := by decide

end AegisOmega.Transfer
