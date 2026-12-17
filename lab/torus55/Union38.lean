/- SPDX-License-Identifier: Apache-2.0
   Twelve unions for a 3 by 3 array of fibres. One mask per base site. -/
import Init
namespace Union38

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
    (p.d && p.e && p.f) ||
    (p.g && p.h && p.i) ||
    (p.a && p.d && p.g) ||
    (p.b && p.e && p.h) ||
    (p.c && p.f && p.i) ||
    (p.a && p.e && p.i) ||
    (p.b && p.f && p.g) ||
    (p.c && p.d && p.h) ||
    (p.a && p.f && p.h) ||
    (p.b && p.d && p.i) ||
    (p.c && p.e && p.g))

def size (p : Mask) := p.a.toNat + p.b.toNat + p.c.toNat + p.d.toNat + p.e.toNat + p.f.toNat + p.g.toNat + p.h.toNat + p.i.toNat
def uabc (p : Mask) := (p.a || p.b || p.c).toNat
def udef (p : Mask) := (p.d || p.e || p.f).toNat
def ughi (p : Mask) := (p.g || p.h || p.i).toNat
def uadg (p : Mask) := (p.a || p.d || p.g).toNat
def ubeh (p : Mask) := (p.b || p.e || p.h).toNat
def ucfi (p : Mask) := (p.c || p.f || p.i).toNat
def uaei (p : Mask) := (p.a || p.e || p.i).toNat
def ubfg (p : Mask) := (p.b || p.f || p.g).toNat
def ucdh (p : Mask) := (p.c || p.d || p.h).toNat
def uafh (p : Mask) := (p.a || p.f || p.h).toNat
def ubdi (p : Mask) := (p.b || p.d || p.i).toNat
def uceg (p : Mask) := (p.c || p.e || p.g).toNat

def localTest (p : Mask) : Bool := !cap p || decide
  (uabc p + udef p + ughi p + uadg p + ubeh p + ucfi p + uaei p + ubfg p + ucdh p + uafh p + ubdi p + uceg p ≤ size p + 6)
def both (f : Bool → Bool) := f false && f true
theorem pick {f : Bool → Bool} (h : both f = true) (x : Bool) : f x = true := by
  cases x
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact (Bool.and_eq_true _ _ |>.mp h).2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem allMasks (p : Mask) : localTest p = true := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := p
  have tested : (both fun a => both fun b => both fun c => both fun d =>
      both fun e => both fun f => both fun g => both fun h => both fun i =>
      localTest ⟨a,b,c,d,e,f,g,h,i⟩) = true := by decide +kernel
  exact (pick (pick (pick (pick (pick (pick (pick (pick (pick tested a) b) c) d) e) f) g) h) i)

def tot (s : List Mask) (f : Mask → Nat) := (s.map f).sum
theorem sumBound (s : List Mask) (ok : s.all cap = true) :
    tot s uabc + tot s udef + tot s ughi + tot s uadg + tot s ubeh + tot s ucfi + tot s uaei + tot s ubfg + tot s ucdh + tot s uafh + tot s ubdi + tot s uceg ≤
      tot s size + 6*s.length := by
  induction s with
  | nil => simp [tot]
  | cons p s ih =>
    have h : cap p = true ∧ s.all cap = true := by simpa using ok
    have hp := allMasks p
    simp only [localTest, h.1, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hp
    specialize ih h.2
    simp only [tot, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem shortLine (s : List Mask) (ok : s.all cap = true)
    (len : s.length = 49) (total : tot s size = 162) :
    tot s uabc ≤ 38 ∨
    tot s udef ≤ 38 ∨
    tot s ughi ≤ 38 ∨
    tot s uadg ≤ 38 ∨
    tot s ubeh ≤ 38 ∨
    tot s ucfi ≤ 38 ∨
    tot s uaei ≤ 38 ∨
    tot s ubfg ≤ 38 ∨
    tot s ucdh ≤ 38 ∨
    tot s uafh ≤ 38 ∨
    tot s ubdi ≤ 38 ∨
    tot s uceg ≤ 38 := by
  have h := sumBound s ok
  omega

end Union38
#print axioms Union38.shortLine
