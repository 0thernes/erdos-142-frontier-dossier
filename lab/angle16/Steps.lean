/-
Alexander Stephen Donahue • Independent Researcher, Spokane, Washington
A periodic obstruction to any method that only forbids short steps.
-/
import Window

set_option autoImplicit false
namespace IntervalColors

def shade (b d x : Nat) :=
  let m := (2*b)^d
  (x/m)%2 + 2*color b d (x%m)

theorem shade_lt {b : Nat} (hb : 0 < b) (d x : Nat) :
    shade b d x < 2 * count b d := by
  let m := (2*b)^d
  have hc := color_lt hb d (x%m)
  have hbit := Nat.mod_lt (x/m) (by decide : 0 < 2)
  change (x/m)%2 + 2*color b d (x%m) < 2*count b d
  omega

private theorem close {m x y : Nat} (hm : 0 < m) (xy : x < y) (near : y ≤ x + m)
    (hp : (x/m)%2 = (y/m)%2) : x/m = y/m := by
  have lo := Nat.div_le_div_right (Nat.le_of_lt xy) (c := m)
  have hi := Nat.div_le_div_right near (c := m)
  rw [Nat.add_div_right _ hm] at hi
  omega

theorem short_step {b d x y z : Nat} (hb : 0 < b) (xy : x < y) (yz : y < z)
    (eq : x+z = 2*y) (near : y ≤ x+(2*b)^d)
    (e₁ : shade b d x = shade b d y) (e₂ : shade b d y = shade b d z) : False := by
  let m := (2*b)^d
  have hm : 0 < m := Nat.pow_pos (Nat.mul_pos (by decide) hb)
  change (x/m)%2 + 2*color b d (x%m) = (y/m)%2 + 2*color b d (y%m) at e₁
  change (y/m)%2 + 2*color b d (y%m) = (z/m)%2 + 2*color b d (z%m) at e₂
  change y ≤ x + m at near
  have dx := Nat.mod_add_div x m
  have dy := Nat.mod_add_div y m
  have dz := Nat.mod_add_div z m
  have i := close hm xy near (by omega)
  have j := close hm yz (by omega) (by omega)
  rw [i] at dx
  rw [← j] at dz
  have a : color b d (x%m) = color b d (y%m) := by omega
  have c : color b d (y%m) = color b d (z%m) := by omega
  have e := mono_constant hb (Nat.le_refl m) (Nat.mod_lt x hm) (Nat.mod_lt y hm)
    (Nat.mod_lt z hm) (by omega) a c
  omega

def AvoidsThrough (n m : Nat) (f : Nat → Nat) (j : Nat) : Prop :=
  ∀ x y z : Nat, x < y → y < z → z < n → x+z = 2*y → y ≤ x+m →
    f x = j → f y = j → f z = j → False

/-- No constraint on n. Even exact sets for the short-step problem
can have density at least 1/(2K). -/
theorem every_length {b : Nat} (hb : 0 < b) (d n : Nat) :
    ∃ j, j < 2*count b d ∧ AvoidsThrough n ((2*b)^d) (shade b d) j ∧
      n ≤ 2*count b d * total n (fun i => hit (shade b d i) j) := by
  obtain ⟨j,hj,hsize⟩ := pigeonhole n (2*count b d) (shade b d)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (shade_lt hb d 0)) (shade_lt hb d)
  refine ⟨j,hj,?_,hsize⟩
  intro x y z xy yz _ eq near fx fy fz
  exact short_step hb xy yz eq near (fx.trans fy.symm) (fy.trans fz.symm)

def TruncatedTarget (r n m p q : Nat) : Prop :=
  ∀ (f : Nat → Nat) (j : Nat), AvoidsThrough n m f j →
    r^p * (total n (fun i => hit (f i) j))^q ≤ n^q

theorem step_needed {b d r n m p q : Nat} (hb : 0 < b) (hn : 0 < n)
    (hk : (2 * count b d) ^ q < r ^ p) (ht : TruncatedTarget r n m p q) :
    (2*b)^d < m := by
  by_cases h : m ≤ (2*b)^d
  · obtain ⟨j,_,free,large⟩ := every_length hb d n
    let a := total n (fun i => hit (shade b d i) j)
    have ha : 0 < a := by
      by_cases e : a = 0
      · change n ≤ 2 * count b d * a at large
        rw [e, Nat.mul_zero] at large
        omega
      omega
    have up : r^p * a^q ≤ n^q := ht _ j (by
      intro x y z xy yz zn eq near
      exact free x y z xy yz zn eq (by omega))
    have low : n^q ≤ (2 * count b d) ^ q * a^q := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left large q
    have strict := Nat.mul_lt_mul_of_pos_right hk (Nat.pow_pos (n := q) ha)
    omega
  omega

end IntervalColors
