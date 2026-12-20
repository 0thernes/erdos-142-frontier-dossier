/- Finite examples from Donahue's Gemini-assisted modules 29 and 71.
   The 20-point set is a lower witness for a known cap size.
   The four-term count includes difference zero. -/
namespace Erdos142.F3FourCap20
def cap20List : List Nat := [0, 1, 3, 9, 15, 16, 19, 25, 26, 27, 35, 59, 61, 62, 63, 64, 70, 73, 74, 80]
def inCap20 (i : Nat) : Bool := cap20List.contains i
def f3Add4 (x y : Nat) : Nat :=
  let a0 := (x % 3 + y % 3) % 3
  let a1 := ((x / 3) % 3 + (y / 3) % 3) % 3
  let a2 := ((x / 9) % 3 + (y / 9) % 3) % 3
  let a3 := ((x / 27) % 3 + (y / 27) % 3) % 3
  a0 + 3 * a1 + 9 * a2 + 27 * a3
def f3Third4 (x y : Nat) : Nat :=
  let s := f3Add4 x y
  f3Add4 s s
def setCard81 (A : Nat → Bool) : Nat :=
  (List.range 81).foldl (fun acc i => acc + if A i then 1 else 0) 0
theorem cap20_card : setCard81 inCap20 = 20 := by
  decide

def noCollinearTriple81 : Bool :=
  cap20List.all (fun a =>
    cap20List.all (fun b =>
      if a == b then true else !inCap20 (f3Third4 a b)))
theorem cap20_is_capset : noCollinearTriple81 = true := by
  decide
end Erdos142.F3FourCap20

namespace Erdos142.OP20MetaFalsifier
def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0 | k + 1 => natFinSum f k + f k

def f5SqQuadric (u : Nat) : Bool :=
  let x0 := u % 5
  let x1 := u / 5
  let q := (x0 * x0 + x1 * x1) % 5
  q == 0 || q == 1
def f5_2Add (u v : Nat) : Nat :=
  ((u % 5 + v % 5) % 5) + 5 * ((u / 5 + v / 5) % 5)
def f5_2Card (A : Nat → Bool) : Nat :=
  natFinSum (fun u => if A u then 1 else 0) 25
def f5_2Count4AP (A : Nat → Bool) : Nat :=
  natFinSum (fun x => natFinSum (fun d =>
    let x1 := f5_2Add x d
    let x2 := f5_2Add x1 d
    let x3 := f5_2Add x2 d
    if A x && A x1 && A x2 && A x3 then 1 else 0) 25) 25

theorem op20_refute_4ap_uniformity_trap1_f5_2 :
    f5_2Card f5SqQuadric = 13 ∧
    f5_2Count4AP f5SqQuadric = 69 ∧
    ¬ (∀ A : Nat → Bool, 625 * f5_2Count4AP A <= (f5_2Card A) ^ 4) := by
  have h1 : f5_2Card f5SqQuadric = 13 := by decide
  have h2 : f5_2Count4AP f5SqQuadric = 69 := by decide
  refine ⟨h1, h2, ?_⟩
  intro hall
  have hbad := hall f5SqQuadric
  rw [h1, h2] at hbad
  omega


def renyi2E_XYZ (w : Nat → Nat) : Nat :=
  natFinSum (fun i => w i * w i) 8
def renyi2E_Z (w : Nat → Nat) : Nat :=
  natFinSum (fun z =>
    let s := natFinSum (fun x => natFinSum (fun y => w (4 * x + 2 * y + z)) 2) 2
    s * s) 2
def renyi2E_XZ (w : Nat → Nat) : Nat :=
  natFinSum (fun x => natFinSum (fun z =>
    let s := natFinSum (fun y => w (4 * x + 2 * y + z)) 2
    s * s) 2) 2
def renyi2E_YZ (w : Nat → Nat) : Nat :=
  natFinSum (fun y => natFinSum (fun z =>
    let s := natFinSum (fun x => w (4 * x + 2 * y + z)) 2
    s * s) 2) 2

def renyi2CounterW (i : Nat) : Nat :=
  if i == 0 then 2 else if i == 2 || i == 4 || i == 7 then 1 else 0

theorem op20_refute_renyi2_submodularity_4pt :
    renyi2E_XYZ renyi2CounterW = 7 ∧
    renyi2E_Z renyi2CounterW = 17 ∧
    renyi2E_XZ renyi2CounterW = 11 ∧
    renyi2E_YZ renyi2CounterW = 11 ∧
    ¬ (∀ w : Nat → Nat, renyi2E_XZ w * renyi2E_YZ w <= renyi2E_XYZ w * renyi2E_Z w) := by
  have h1 : renyi2E_XYZ renyi2CounterW = 7 := by decide
  have h2 : renyi2E_Z renyi2CounterW = 17 := by decide
  have h3 : renyi2E_XZ renyi2CounterW = 11 := by decide
  have h4 : renyi2E_YZ renyi2CounterW = 11 := by decide
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro hall
  have hbad := hall renyi2CounterW
  rw [h1, h2, h3, h4] at hbad
  omega


def z23QuadWitness (x : Nat) : Bool :=
  let r := (x * x) % 23
  r == 1 || r == 2 || r == 3 || r == 4 || r == 8
def cardZ (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N
def count5APStepZ (N : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  natFinSum (fun x =>
    if A x && A ((x + d) % N) && A ((x + 2 * d) % N) && A ((x + 3 * d) % N) && A ((x + 4 * d) % N) then 1 else 0) N

theorem op20_refute_k5_popular_diff_z23 :
    cardZ 23 z23QuadWitness = 10 ∧
    (∀ d : Fin 23, 0 < d.val → count5APStepZ 23 z23QuadWitness d.val = 0) ∧
    ¬ (∀ A : Nat → Bool, 0 < cardZ 23 A →
        ∃ d, 0 < d ∧ d < 23 ∧ (cardZ 23 A) ^ 5 <= count5APStepZ 23 A d * 23 ^ 4) := by
  have hcard : cardZ 23 z23QuadWitness = 10 := by decide
  have hzero : ∀ d : Fin 23, 0 < d.val → count5APStepZ 23 z23QuadWitness d.val = 0 := by decide
  refine ⟨hcard, hzero, ?_⟩
  intro hall
  match hall z23QuadWitness (by omega) with
  | ⟨d, hd_pos, hd_lt, hge⟩ =>
    have hz := hzero ⟨d, hd_lt⟩ hd_pos
    rw [hcard, hz] at hge
    omega
end Erdos142.OP20MetaFalsifier

#print axioms Erdos142.F3FourCap20.cap20_card
#print axioms Erdos142.F3FourCap20.cap20_is_capset
#print axioms Erdos142.OP20MetaFalsifier.op20_refute_4ap_uniformity_trap1_f5_2
#print axioms Erdos142.OP20MetaFalsifier.op20_refute_renyi2_submodularity_4pt
#print axioms Erdos142.OP20MetaFalsifier.op20_refute_k5_popular_diff_z23
