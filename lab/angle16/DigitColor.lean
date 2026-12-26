/-
Alexander Stephen Donahue • Independent Researcher, Spokane, Washington
A finite interval obstruction from a centered Behrend coloring.
-/
import Std

set_option autoImplicit false
namespace IntervalColors

def bit (b x : Nat) := (x / b) % 2
def tail (b x : Nat) := (x / b) / 2
def weight (b u : Nat) := u * (b - 1 - u)
def span (b : Nat) := (b - 1) ^ 2 / 4

private theorem split (b x : Nat) :
    x = x % b + b * bit b x + (2 * b) * tail b x := by
  have h := Nat.mod_add_div x b
  have i : bit b x + 2 * tail b x = x / b := Nat.mod_add_div (x / b) 2
  rw [← i] at h
  calc
    _ = _ := h.symm
    _ = _ := by grind

private theorem shortTail {b d x : Nat} (hb : 0 < b)
    (h : x < (2 * b) ^ (d+1)) : tail b x < (2 * b) ^ d := by
  rw [Nat.pow_succ, Nat.mul_comm] at h
  have hs := split b x
  exact (Nat.mul_lt_mul_left (by omega : 0 < 2*b)).mp (by omega)

private theorem weight_le {u b : Nat} (hu : u < b) : weight b u ≤ span b := by
  let v := b - 1 - u
  have hv : u + v = b - 1 := by unfold v; omega
  change u * v ≤ (b-1)^2 / 4
  have h : 4 * (u*v) ≤ (u+v)^2 := by
    rcases Nat.le_total u v with huv | hvu
    · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le huv
      have : (u+v)^2 = 4*(u*v) + w*w := by rw [hw]; grind
      omega
    · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hvu
      have : (u+v)^2 = 4*(u*v) + w*w := by rw [hw]; grind
      omega
  rw [hv] at h
  omega

private theorem ordered {b u v w : Nat} (hw : w < b) (h : u+w = 2*v) (hle : u ≤ w) :
    weight b u + weight b w ≤ 2 * weight b v ∧
    (weight b u + weight b w = 2 * weight b v → u = w) := by
  obtain ⟨t, ht⟩ : ∃ t, v = u + t := Nat.exists_eq_add_of_le (by omega)
  have hw' : w = u + 2*t := by omega
  let a := b - 1 - w
  have hu : b - 1 - u = a + 2*t := by unfold a; omega
  have hv : b - 1 - v = a + t := by unfold a; omega
  have key : 2 * weight b v = weight b u + weight b w + 2*(t*t) := by
    unfold weight
    rw [hu, hv]
    change 2 * (v * (a+t)) = u * (a+2*t) + w*a + 2*(t*t)
    rw [ht, hw']
    grind
  refine ⟨by omega, fun he => ?_⟩
  by_cases h0 : t = 0
  · omega
  have ht0 : 0 < t := by omega
  have := Nat.mul_pos ht0 ht0
  omega

private theorem concave {b u v w : Nat} (hu : u < b) (hw : w < b) (h : u+w = 2*v) :
    weight b u + weight b w ≤ 2 * weight b v ∧
    (weight b u + weight b w = 2 * weight b v → u = w) := by
  rcases Nat.le_total u w with le | le
  · exact ordered hw h le
  have := ordered hu (show w+u = 2*v by omega) le
  omega

private theorem noCarry {b x y z : Nat} (hb : 0 < b)
    (h : x+z = 2*y) (hxy : bit b x = bit b y) (hyz : bit b y = bit b z) :
    x % b + z % b = 2 * (y % b) ∧ tail b x + tail b z = 2 * tail b y := by
  have hx := split b x
  have hy := split b y
  have hz := split b z
  rw [hxy] at hx
  rw [← hyz] at hz
  have eq : (x % b + z % b) + (2*b) * (tail b x + tail b z) =
      (2 * (y % b)) + (2*b) * (2 * tail b y) := by
    rw [Nat.left_distrib, Nat.mul_left_comm (2*b) 2]
    omega
  have hm := congrArg (fun n => n % (2*b)) eq
  have a := Nat.mod_lt x hb
  have c := Nat.mod_lt z hb
  have m := Nat.mod_lt y hb
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show x % b + z % b < 2 * b by omega),
    Nat.mod_eq_of_lt (show 2 * (y % b) < 2*b by omega)] at hm
  exact ⟨hm, Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*b) (by omega)⟩

def tag (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, x => bit b x + 2 * tag b d (tail b x)

def score (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, x => weight b (x % b) + score b d (tail b x)

def color (b d x : Nat) := tag b d x + 2^d * score b d x
def count (b d : Nat) := 2^d * (d * span b + 1)

theorem tag_lt (b d x : Nat) : tag b d x < 2^d := by
  induction d generalizing x with
  | zero => simp [tag]
  | succ d ih =>
    have h : bit b x < 2 := Nat.mod_lt _ (by decide)
    have := ih (tail b x)
    rw [tag, Nat.pow_succ]
    omega

theorem score_le {b : Nat} (hb : 0 < b) (d x : Nat) :
    score b d x ≤ d * span b := by
  induction d generalizing x with
  | zero => simp [score]
  | succ d ih =>
    have := ih (tail b x)
    have := weight_le (Nat.mod_lt x hb)
    rw [score, Nat.succ_mul]
    omega

theorem color_lt {b : Nat} (hb : 0 < b) (d x : Nat) :
    color b d x < count b d := by
  have ht := tag_lt b d x
  have hs := Nat.mul_le_mul_left (2^d) (score_le hb d x)
  unfold color count
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem same {b d x y : Nat} (h : color b d x = color b d y) :
    tag b d x = tag b d y ∧ score b d x = score b d y := by
  have h2 : 0 < 2^d := Nat.pow_pos (by decide)
  unfold color at h
  have ht := congrArg (fun a => a % 2^d) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (tag_lt b d x), Nat.mod_eq_of_lt (tag_lt b d y)] at ht
  exact ⟨ht, Nat.eq_of_mul_eq_mul_left h2 (by omega)⟩

private theorem step {b d x y : Nat} (h : tag b (d+1) x = tag b (d+1) y) :
    bit b x = bit b y ∧ tag b d (tail b x) = tag b d (tail b y) := by
  have hx : bit b x < 2 := Nat.mod_lt _ (by decide)
  have hy : bit b y < 2 := Nat.mod_lt _ (by decide)
  rw [tag, tag] at h
  omega

theorem score_mid {b : Nat} (hb : 0 < b) (d : Nat) {x y z : Nat}
    (hx : x < (2*b)^d) (hy : y < (2*b)^d) (hz : z < (2*b)^d)
    (h : x + z = 2*y) (hxy : tag b d x = tag b d y) (hyz : tag b d y = tag b d z) :
    score b d x + score b d z ≤ 2 * score b d y ∧
    (score b d x + score b d z = 2 * score b d y → x = z) := by
  induction d generalizing x y z with
  | zero =>
    simp only [Nat.pow_zero] at hx hz
    simp only [score]
    omega
  | succ d ih =>
    obtain ⟨h₁, h₂⟩ := step hxy
    obtain ⟨h₃, h₄⟩ := step hyz
    obtain ⟨lo, hi⟩ := noCarry hb h h₁ h₃
    obtain ⟨hw, hw'⟩ := concave (Nat.mod_lt x hb) (Nat.mod_lt z hb) lo
    obtain ⟨ht, ht'⟩ := ih (shortTail hb hx) (shortTail hb hy) (shortTail hb hz) hi h₂ h₄
    simp only [score]
    refine ⟨by omega, fun he => ?_⟩
    have hp := hw' (by omega)
    have hq := ht' (by omega)
    calc
      x = _ := split b x
      _ = _ := by rw [hp,h₁,h₃,hq]
      _ = z := (split b z).symm

/-- Equal colors on an arithmetic progression force it to be constant. -/
theorem mono_constant {b d n x y z : Nat} (hb : 0 < b) (hn : n ≤ (2*b)^d)
    (hx : x < n) (hy : y < n) (hz : z < n) (h : x+z = 2*y)
    (hxy : color b d x = color b d y) (hyz : color b d y = color b d z) :
    x = y ∧ y = z := by
  obtain ⟨tx,sx⟩ := same hxy
  obtain ⟨ty,sy⟩ := same hyz
  have he := (score_mid hb d (Nat.lt_of_lt_of_le hx hn) (Nat.lt_of_lt_of_le hy hn)
    (Nat.lt_of_lt_of_le hz hn) h tx ty).2 (by omega)
  omega

end IntervalColors
