import Init

/-! Incidence bounds on normalized 163-point profiles. The input is a
list of vertical masks with multiplicities. Coordinates are row-major
on the 3 by 3 affine plane. This file uses no geometric search result. -/

namespace FibreOverlap

structure Mask where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool
  i : Bool

def cap (p : Mask) : Bool :=
  !((p.a && p.b && p.c) ||
    (p.a && p.d && p.g) ||
    (p.a && p.e && p.i) ||
    (p.a && p.f && p.h) ||
    (p.b && p.d && p.i) ||
    (p.b && p.e && p.h) ||
    (p.b && p.f && p.g) ||
    (p.c && p.d && p.h) ||
    (p.c && p.e && p.g) ||
    (p.c && p.f && p.i) ||
    (p.d && p.e && p.f) ||
    (p.g && p.h && p.i))

def two (x y z : Bool) := if x.toNat + y.toNat + z.toNat = 2 then 1 else 0
def abc (p : Mask) := two p.a p.b p.c
def adg (p : Mask) := two p.a p.d p.g
def aei (p : Mask) := two p.a p.e p.i
def afh (p : Mask) := two p.a p.f p.h
def bdi (p : Mask) := two p.b p.d p.i
def beh (p : Mask) := two p.b p.e p.h
def bfg (p : Mask) := two p.b p.f p.g

def localTest (p : Mask) : Bool :=
  !cap p || decide (
    3*p.a.toNat + p.b.toNat + p.c.toNat + p.d.toNat + p.e.toNat + p.f.toNat + p.g.toNat + p.h.toNat + p.i.toNat
      ≤ 3 + abc p + adg p + aei p + afh p ∧
    4*(p.a.toNat + p.b.toNat) + 2*p.c.toNat +
      3*(p.d.toNat + p.e.toNat + p.f.toNat + p.g.toNat + p.h.toNat + p.i.toNat)
      ≤ 8 + 2*(adg p + aei p + afh p + bdi p + beh p + bfg p))

def both (f : Bool → Bool) := f false && f true

theorem pick {f : Bool → Bool} (h : both f = true) (x : Bool) : f x = true := by
  cases x
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact (Bool.and_eq_true _ _ |>.mp h).2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem allMasks (p : Mask) : localTest p = true := by
  obtain ⟨a, b, c, d, e, f, g, h, i⟩ := p
  have tested : (both fun a => both fun b => both fun c => both fun d => both fun e => both fun f => both fun g => both fun h => both fun i =>
      localTest ⟨a, b, c, d, e, f, g, h, i⟩) = true := by decide +kernel
  exact (pick (pick (pick (pick (pick (pick (pick (pick (pick tested a) b) c) d) e) f) g) h) i)

abbrev Plane := List (Nat × Mask)

def weight (x : Nat × Mask) := x.1
def rows (s : Plane) := (s.map weight).sum
def count (s : Plane) (f : Mask → Nat) := (s.map fun x => x.1 * f x.2).sum
def col (s : Plane) (f : Mask → Bool) := count s (fun p => (f p).toNat)
def valid (s : Plane) := s.all fun x => cap x.2

theorem singleSum (s : Plane) (ok : valid s = true) :
    3*col s Mask.a + col s Mask.b + col s Mask.c + col s Mask.d + col s Mask.e +
      col s Mask.f + col s Mask.g + col s Mask.h + col s Mask.i ≤
      3*rows s + count s abc + count s adg + count s aei + count s afh := by
  induction s with
  | nil => simp [rows, col, count]
  | cons x xs ih =>
    obtain ⟨m,p⟩ := x
    have h : cap p = true ∧ valid xs = true := by simpa [valid] using ok
    have z := allMasks p
    simp only [localTest, h.1, Bool.not_true, Bool.false_or, decide_eq_true_eq] at z
    have v := Nat.mul_le_mul_left m z.1
    simp only [Nat.mul_add, Nat.mul_left_comm m 3, Nat.mul_comm m 3] at v
    specialize ih h.2
    simp only [rows, col, count, List.map_cons, List.sum_cons, weight] at ih ⊢
    omega

def singleProfile (s : Plane) : Bool :=
  valid s && decide (rows s = 49 ∧
    col s Mask.a = 19 ∧
    col s Mask.b = 18 ∧
    col s Mask.c = 18 ∧
    col s Mask.d = 18 ∧
    col s Mask.e = 18 ∧
    col s Mask.f = 18 ∧
    col s Mask.g = 18 ∧
    col s Mask.h = 18 ∧
    col s Mask.i = 18)

theorem singleBound (s : Plane) (h : singleProfile s = true) :
    count s abc ≥ 14 ∨
    count s adg ≥ 14 ∨
    count s aei ≥ 14 ∨
    count s afh ≥ 14 := by
  simp only [singleProfile, Bool.and_eq_true, decide_eq_true_eq] at h
  have k := singleSum s h.1
  omega

def singleExample : Plane :=
  [(6, ⟨false, false, false, false, true, true, true, true, false⟩),
   (2, ⟨false, false, false, true, false, true, true, false, true⟩),
   (1, ⟨false, false, true, false, false, false, true, false, true⟩),
   (7, ⟨false, false, true, true, true, false, false, false, false⟩),
   (7, ⟨false, true, false, false, false, true, false, false, true⟩),
   (1, ⟨false, true, false, true, false, false, false, true, false⟩),
   (6, ⟨false, true, true, false, false, false, true, true, false⟩),
   (3, ⟨true, false, false, false, true, true, true, false, false⟩),
   (8, ⟨true, false, false, true, false, false, false, false, true⟩),
   (1, ⟨true, false, true, false, false, false, false, false, false⟩),
   (1, ⟨true, false, true, false, false, false, false, true, false⟩),
   (2, ⟨true, false, true, false, true, false, false, false, false⟩),
   (4, ⟨true, true, false, false, false, false, false, true, false⟩)]

theorem singleSharp :
    singleProfile singleExample = true ∧
    count singleExample abc ≤ 14 ∧
    count singleExample adg ≤ 14 ∧
    count singleExample aei ≤ 14 ∧
    count singleExample afh ≤ 14 := by decide +kernel

theorem doubleSum (s : Plane) (ok : valid s = true) :
    4*(col s Mask.a + col s Mask.b) + 2*col s Mask.c +
      3*(col s Mask.d + col s Mask.e + col s Mask.f + col s Mask.g + col s Mask.h + col s Mask.i) ≤
      8*rows s +
        2*(count s adg + count s aei + count s afh + count s bdi + count s beh + count s bfg) := by
  induction s with
  | nil => simp [rows, col, count]
  | cons x xs ih =>
    obtain ⟨m,p⟩ := x
    have h : cap p = true ∧ valid xs = true := by simpa [valid] using ok
    have z := allMasks p
    simp only [localTest, h.1, Bool.not_true, Bool.false_or, decide_eq_true_eq] at z
    have v := Nat.mul_le_mul_left m z.2
    simp only [Nat.mul_add, Nat.mul_left_comm m 4, Nat.mul_left_comm m 2, Nat.mul_left_comm m 3, Nat.mul_comm m 8] at v
    specialize ih h.2
    simp only [rows, col, count, List.map_cons, List.sum_cons, weight] at ih ⊢
    omega

def doubleProfile (s : Plane) : Bool :=
  valid s && decide (rows s = 49 ∧
    col s Mask.a = 19 ∧
    col s Mask.b = 19 ∧
    col s Mask.c = 17 ∧
    col s Mask.d = 18 ∧
    col s Mask.e = 18 ∧
    col s Mask.f = 18 ∧
    col s Mask.g = 18 ∧
    col s Mask.h = 18 ∧
    col s Mask.i = 18)

theorem doubleBound (s : Plane) (h : doubleProfile s = true) :
    count s adg ≥ 10 ∨
    count s aei ≥ 10 ∨
    count s afh ≥ 10 ∨
    count s bdi ≥ 10 ∨
    count s beh ≥ 10 ∨
    count s bfg ≥ 10 := by
  simp only [doubleProfile, Bool.and_eq_true, decide_eq_true_eq] at h
  have k := doubleSum s h.1
  omega

def doubleExample : Plane :=
  [(4, ⟨false, false, false, false, true, true, true, false, true⟩),
   (5, ⟨false, false, false, true, false, true, false, true, true⟩),
   (9, ⟨false, false, false, true, true, false, true, true, false⟩),
   (4, ⟨false, false, true, false, false, false, true, false, true⟩),
   (3, ⟨false, false, true, false, true, true, false, false, false⟩),
   (1, ⟨false, true, true, false, true, true, false, false, false⟩),
   (4, ⟨false, true, true, true, false, true, false, false, false⟩),
   (4, ⟨true, false, true, false, false, false, false, true, true⟩),
   (1, ⟨true, false, true, false, true, true, false, false, false⟩),
   (13, ⟨true, true, false, false, false, false, false, false, false⟩),
   (1, ⟨true, true, false, false, false, false, true, false, true⟩)]

theorem doubleSharp :
    doubleProfile doubleExample = true ∧
    count doubleExample adg ≤ 10 ∧
    count doubleExample aei ≤ 10 ∧
    count doubleExample afh ≤ 10 ∧
    count doubleExample bdi ≤ 10 ∧
    count doubleExample beh ≤ 10 ∧
    count doubleExample bfg ≤ 10 := by decide +kernel

end FibreOverlap

#print axioms FibreOverlap.singleBound
#print axioms FibreOverlap.doubleBound
#print axioms FibreOverlap.singleSharp
#print axioms FibreOverlap.doubleSharp
