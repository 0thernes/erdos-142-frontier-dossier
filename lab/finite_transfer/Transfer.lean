/-
Finite translation and smoothing over (F₅ⁿ)².
Adapted from A. S. Donahue's iteration 132 draft (module 127,
Gemini-assisted). The four main theorem statements retain their original
hypotheses. The final corollary joins them under an explicit covering
hypothesis. Tested with Lean 4.36.0, using only the default prelude.
-/
namespace Erdos142.M03_2D_AlmostPeriodMassTransfer

/-! ### Part 1: Finite Sums over `Int`, 2D Cauchy–Schwarz & `F_5^n` Group Arithmetic -/
def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0 | k + 1 => intFinSum f k + f k

theorem intFinSum_congr {f g : Nat → Int} : ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl | k + 1, h => by simp only [intFinSum]; rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intFinSum_zero : ∀ k, intFinSum (fun _ => (0 : Int)) k = 0
  | 0 => rfl | k + 1 => by simp [intFinSum, intFinSum_zero k]

theorem intFinSum_add (f g : Nat → Int) : ∀ k, intFinSum (fun i => f i + g i) k = intFinSum f k + intFinSum g k
  | 0 => by simp [intFinSum] | k + 1 => by simp only [intFinSum]; rw [intFinSum_add f g k]; omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) : ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum] | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_left c f k]; grind

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) : ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum] | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_right c f k]; grind

theorem intFinSum_mono {f g : Nat → Int} : ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0 | k + 1, h => by simp only [intFinSum]; have := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi)); have := h k (Nat.lt_succ_self k); omega

theorem intFinSum_nonneg {f : Nat → Int} (k : Nat) (h : ∀ i, i < k → 0 <= f i) : 0 <= intFinSum f k := by
  have := intFinSum_mono k h; rw [intFinSum_zero] at this; exact this

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m k, intFinSum (fun i => intFinSum (fun j => F i j) k) m = intFinSum (fun j => intFinSum (fun i => F i j) m) k
  | 0, k => by simp only [intFinSum, intFinSum_zero]
  | m + 1, k => by simp only [intFinSum]; rw [intFinSum_swap F m k, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem intFinSum_base5_split (f : Nat → Int) :
    ∀ m, intFinSum f (5 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have hs : ∀ k, intFinSum f (5 * m + k) = intFinSum f (5 * m) + intFinSum (fun r => f (r + 5 * m)) k := by
      intro k
      induction k with
      | zero => simp [intFinSum]
      | succ r ihr =>
        rw [← Nat.add_assoc, intFinSum, intFinSum, ihr, Nat.add_comm r (5 * m)]
        omega
    rw [Nat.mul_succ, hs 5, intFinSum_base5_split f m, ← intFinSum_add]
    apply intFinSum_congr 5; intro r _; simp [intFinSum]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 := Int.mul_nonneg hn hn
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using h1

theorem int_cs_2d (a b : Nat → Nat → Int) (m k : Nat) :
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) <=
    (intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m) := by
  let S := intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m
  let A := intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m
  let B := intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s; have hnn := intFinSum_nonneg m (fun i _ => intFinSum_nonneg k (fun j _ => int_sq_nonneg (t * a i j + s * b i j)))
    have he : intFinSum (fun i => intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      have hi : ∀ i, i < m → intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k =
          (t * t) * intFinSum (fun j => a i j * a i j) k + 2 * (t * s) * intFinSum (fun j => a i j * b i j) k +
          (s * s) * intFinSum (fun j => b i j * b i j) k := by
        intro i _
        rw [intFinSum_congr k (fun j _ => by grind : ∀ j, j < k → (t * a i j + s * b i j) * (t * a i j + s * b i j) =
              (t * t) * (a i j * a i j) + 2 * (t * s) * (a i j * b i j) + (s * s) * (b i j * b i j)),
            intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
      rw [intFinSum_congr m hi, intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [he] at hnn; exact hnn
  change S * S <= A * B
  by_cases hB0 : B = 0
  · have h1 := hq 1 (-(A + 1) * S)
    rw [hB0, Int.mul_zero, Int.add_zero, Int.one_mul, Int.one_mul] at h1
    by_cases hnz : S = 0
    · simp [hnz, hB0]
    have hsq : 1 <= S * S := by
      by_cases hp : 1 <= S
      · exact Int.mul_le_mul hp hp (by omega) (by omega)
      have hn : 1 <= -S := by omega
      have h : 1 <= (-S) * (-S) := Int.mul_le_mul hn hn (by omega) (by omega)
      simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using h
    have hm := Int.mul_le_mul_of_nonneg_left hsq (by omega : 0 <= A + 1)
    rw [Int.mul_one] at hm
    have hre : 2 * (-(A + 1) * S) * S = -2 * ((A + 1) * (S * S)) := by grind
    rw [Int.one_mul, hre] at h1
    omega
  · have hBpos : 0 < B := by omega
    have h1 := hq B (-S)

    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B = B * (A * B - S * S) := by grind
    rw [hid] at h1
    by_cases hle : S * S <= A * B; · exact hle
    · exfalso; have := Int.mul_neg_of_pos_of_neg hBpos (by omega : A * B - S * S < 0); omega

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Sub (n x y : Nat) : Nat := f5Add n x (f5Neg n y)

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    unfold f5Add; rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih); rw [Nat.mul_succ] at this; omega

theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    unfold f5Neg; rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (5 - x % 5) (by omega : 0 < 5)
    have ih := f5Neg_lt n (x / 5)
    have := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih); rw [Nat.mul_succ] at this; omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by simp [f5Add] at hx ⊢; omega
  | n + 1, x, hx => by
    unfold f5Add; simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have := Nat.div_add_mod x 5; omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl | n + 1, x, y => by unfold f5Add; rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f5Add]
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5 := by rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5) := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    have he : ∀ a b c : Nat, ((a + b) % 5 + c) % 5 = (a + (b + c) % 5) % 5 := by
      intro a b c
      omega
    rw [he]

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    unfold f5Add f5Neg
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Add_neg_self n (x / 5)]
    have hlt := Nat.mod_lt x (by omega : 0 < 5)
    have h0 : (x % 5 + (5 - x % 5) % 5) % 5 = 0 := by
      cases h : x % 5 with
      | zero => simp
      | succ r => cases r with | zero => simp | succ r2 => cases r2 with | zero => simp | succ r3 => cases r3 with | zero => simp | succ r4 => omega
    rw [h0]

theorem f5Neg_neg (n a : Nat) (ha : a < 5 ^ n) : f5Neg n (f5Neg n a) = a := by
  have h1 : f5Add n (f5Neg n (f5Neg n a)) (f5Add n (f5Neg n a) a) = f5Neg n (f5Neg n a) := by
    rw [f5Add_comm n (f5Neg n a) a, f5Add_neg_self, f5Add_zero_right n _ (f5Neg_lt n _)]
  rw [← f5Add_assoc, f5Add_comm n (f5Neg n (f5Neg n a)), f5Add_neg_self, f5Add_comm, f5Add_zero_right n a ha] at h1
  exact h1.symm

theorem intFinSum_f5_translate (f : Nat → Int) :
    ∀ n a, intFinSum (fun x => f (f5Add n x a)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, _ => by simp [intFinSum, f5Add]
  | n + 1, a => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 → intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) a)) (5 ^ n) =
        intFinSum (fun q => f ((r + a % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n → f5Add (n + 1) (r + 5 * q) a = (r + a % 5) % 5 + 5 * f5Add n q (a / 5) := by
        intro q _; rw [f5Add]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_translate (fun u => f ((r + a % 5) % 5 + 5 * u)) n (a / 5)
    rw [intFinSum_congr 5 hstep]
    let g : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have h5 : ∀ c : Fin 5, intFinSum (fun r => g ((r + c.val) % 5)) 5 = intFinSum g 5 := by
      intro c; match c with | ⟨0, _⟩ => simp [intFinSum] | ⟨1, _⟩ => simp [intFinSum]; omega | ⟨2, _⟩ => simp [intFinSum]; omega | ⟨3, _⟩ => simp [intFinSum]; omega | ⟨4, _⟩ => simp [intFinSum]; omega
    exact h5 ⟨a % 5, Nat.mod_lt a (by omega)⟩

theorem intFinSum_f5_neg (f : Nat → Int) :
    ∀ n, intFinSum (fun x => f (f5Neg n x)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0 => by simp [intFinSum, f5Neg]
  | n + 1 => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 → intFinSum (fun q => f (f5Neg (n + 1) (r + 5 * q))) (5 ^ n) =
        intFinSum (fun q => f ((5 - r) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n → f5Neg (n + 1) (r + 5 * q) = (5 - r) % 5 + 5 * f5Neg n q := by
        intro q _; rw [f5Neg]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_neg (fun u => f ((5 - r) % 5 + 5 * u)) n
    rw [intFinSum_congr 5 hstep]; simp [intFinSum]; omega

/-! ### Squared defects, smoothing and extraction -/
def L2_defect2D (n : Nat) (F : Nat → Nat → Int) (t1 t2 : Nat) : Int :=
  intFinSum (fun x => intFinSum (fun y =>
    (F (f5Add n x t1) (f5Add n y t2) - F x y) * (F (f5Add n x t1) (f5Add n y t2) - F x y)) (5 ^ n)) (5 ^ n)

def card2D (n : Nat) (H : Nat → Nat → Bool) : Int :=
  intFinSum (fun h => intFinSum (fun g => if H h g then 1 else 0) (5 ^ n)) (5 ^ n)

def smoothH (n : Nat) (H : Nat → Nat → Bool) (F : Nat → Nat → Int) (x y : Nat) : Int :=
  intFinSum (fun h => intFinSum (fun g => if H h g then F (f5Add n x h) (f5Add n y g) else 0) (5 ^ n)) (5 ^ n)

def inner2D (n : Nat) (A B : Nat → Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun y => A x y * B x y) (5 ^ n)) (5 ^ n)

theorem L2_defect2D_neg (n : Nat) (F : Nat → Nat → Int) (t1 t2 : Nat) :
    L2_defect2D n F (f5Neg n t1) (f5Neg n t2) = L2_defect2D n F t1 t2 := by
  unfold L2_defect2D
  rw [← intFinSum_f5_translate (fun x => intFinSum (fun y => (F (f5Add n x (f5Neg n t1)) (f5Add n y (f5Neg n t2)) - F x y) * (F (f5Add n x (f5Neg n t1)) (f5Add n y (f5Neg n t2)) - F x y)) (5 ^ n)) n t1]
  apply intFinSum_congr (5 ^ n); intro x hx
  rw [← intFinSum_f5_translate (fun y => (F (f5Add n (f5Add n x t1) (f5Neg n t1)) (f5Add n y (f5Neg n t2)) - F (f5Add n x t1) y) * (F (f5Add n (f5Add n x t1) (f5Neg n t1)) (f5Add n y (f5Neg n t2)) - F (f5Add n x t1) y)) n t2]
  apply intFinSum_congr (5 ^ n); intro y hy
  have ex : f5Add n (f5Add n x t1) (f5Neg n t1) = x := by rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]
  have ey : f5Add n (f5Add n y t2) (f5Neg n t2) = y := by rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n y hy]
  rw [ex, ey]; grind

theorem L2_defect2D_add (n : Nat) (F : Nat → Nat → Int) (t1 t2 u1 u2 : Nat) :
    L2_defect2D n F (f5Add n t1 u1) (f5Add n t2 u2) <= 2 * (L2_defect2D n F t1 t2 + L2_defect2D n F u1 u2) := by
  unfold L2_defect2D
  have h2sq : ∀ a b : Int, (a + b) * (a + b) <= 2 * (a * a + b * b) := fun a b => by have := int_sq_nonneg (a - b); grind
  have hpt : ∀ x y,
      (F (f5Add n x (f5Add n t1 u1)) (f5Add n y (f5Add n t2 u2)) - F x y) * (F (f5Add n x (f5Add n t1 u1)) (f5Add n y (f5Add n t2 u2)) - F x y) <=
      2 * ((F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2)) *
           (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2)) +
           (F (f5Add n x t1) (f5Add n y t2) - F x y) * (F (f5Add n x t1) (f5Add n y t2) - F x y)) := by
    intro x y; rw [← f5Add_assoc n x t1 u1, ← f5Add_assoc n y t2 u2]
    have := h2sq (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2))
                 (F (f5Add n x t1) (f5Add n y t2) - F x y); grind
  have hm := intFinSum_mono (5 ^ n) (fun x _ => intFinSum_mono (5 ^ n) (fun y _ => hpt x y))
  simp only [intFinSum_mul_left, intFinSum_add] at hm
  have htr : intFinSum (fun x => intFinSum (fun y =>
        (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2)) *
        (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2))) (5 ^ n)) (5 ^ n) =
      intFinSum (fun x => intFinSum (fun y => (F (f5Add n x u1) (f5Add n y u2) - F x y) * (F (f5Add n x u1) (f5Add n y u2) - F x y)) (5 ^ n)) (5 ^ n) := by
    rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_f5_translate (fun y' =>
          (F (f5Add n (f5Add n x t1) u1) (f5Add n y' u2) - F (f5Add n x t1) y') *
          (F (f5Add n (f5Add n x t1) u1) (f5Add n y' u2) - F (f5Add n x t1) y')) n t2)]
    exact intFinSum_f5_translate (fun x' => intFinSum (fun y' => (F (f5Add n x' u1) (f5Add n y' u2) - F x' y') * (F (f5Add n x' u1) (f5Add n y' u2) - F x' y')) (5 ^ n)) n t1
  rw [htr] at hm; omega

/-- Bound the squared defect of a four-term sum and difference. -/
theorem m03_2d_fourfold_almost_period_defect (n : Nat) (F : Nat → Nat → Int)
    (a1 a2 b1 b2 c1 c2 d1 d2 : Nat) :
    L2_defect2D n F (f5Add n (f5Add n a1 b1) (f5Add n (f5Neg n c1) (f5Neg n d1)))
                    (f5Add n (f5Add n a2 b2) (f5Add n (f5Neg n c2) (f5Neg n d2))) <=
    4 * (L2_defect2D n F a1 a2 + L2_defect2D n F b1 b2 + L2_defect2D n F c1 c2 + L2_defect2D n F d1 d2) := by
  have h1 := L2_defect2D_add n F (f5Add n a1 b1) (f5Add n a2 b2) (f5Add n (f5Neg n c1) (f5Neg n d1)) (f5Add n (f5Neg n c2) (f5Neg n d2))
  have h2 := L2_defect2D_add n F a1 a2 b1 b2
  have h3 := L2_defect2D_add n F (f5Neg n c1) (f5Neg n c2) (f5Neg n d1) (f5Neg n d2)
  rw [L2_defect2D_neg n F c1 c2, L2_defect2D_neg n F d1 d2] at h3
  omega

/-- The smoothing error bound holds for every indicator. -/
theorem m03_2d_subgroup_H_smoothing_L2_error (n : Nat) (H : Nat → Nat → Bool) (F : Nat → Nat → Int) :
    intFinSum (fun x => intFinSum (fun y =>
      (card2D n H * F x y - smoothH n H F x y) * (card2D n H * F x y - smoothH n H F x y)) (5 ^ n)) (5 ^ n) <=
    card2D n H * intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D n F h g else 0) (5 ^ n)) (5 ^ n) := by
  have hpt : ∀ x y,
      (card2D n H * F x y - smoothH n H F x y) * (card2D n H * F x y - smoothH n H F x y) <=
      card2D n H * intFinSum (fun h => intFinSum (fun g =>
        if H h g then (F (f5Add n x h) (f5Add n y g) - F x y) * (F (f5Add n x h) (f5Add n y g) - F x y) else 0) (5 ^ n)) (5 ^ n) := by
    intro x y
    let indH : Nat → Nat → Int := fun h g => if H h g then 1 else 0
    have hdiff : smoothH n H F x y - card2D n H * F x y =
        intFinSum (fun h => intFinSum (fun g => indH h g * (indH h g * (F (f5Add n x h) (f5Add n y g) - F x y))) (5 ^ n)) (5 ^ n) := by
      unfold smoothH card2D indH
      rw [← intFinSum_mul_right, intFinSum_congr (5 ^ n) (fun h _ => (intFinSum_mul_right (F x y) _ (5 ^ n)).symm)]
      have hsub_sum : ∀ (u v : Nat → Int) k, intFinSum u k - intFinSum v k = intFinSum (fun i => u i - v i) k := by
        intro u v k; induction k with | zero => simp [intFinSum] | succ r ih => simp only [intFinSum]; omega
      rw [hsub_sum]; apply intFinSum_congr (5 ^ n); intro h _
      rw [hsub_sum]; apply intFinSum_congr (5 ^ n); intro g _
      cases H h g <;> simp
    have hcs := int_cs_2d indH (fun h g => indH h g * (F (f5Add n x h) (f5Add n y g) - F x y)) (5 ^ n) (5 ^ n)
    rw [← hdiff] at hcs
    have hA : intFinSum (fun h => intFinSum (fun g => indH h g * indH h g) (5 ^ n)) (5 ^ n) = card2D n H := by
      unfold card2D indH; apply intFinSum_congr (5 ^ n); intro h _; apply intFinSum_congr (5 ^ n); intro g _; cases H h g <;> simp
    have hB : intFinSum (fun h => intFinSum (fun g => (indH h g * (F (f5Add n x h) (f5Add n y g) - F x y)) * (indH h g * (F (f5Add n x h) (f5Add n y g) - F x y))) (5 ^ n)) (5 ^ n) =
              intFinSum (fun h => intFinSum (fun g => if H h g then (F (f5Add n x h) (f5Add n y g) - F x y) * (F (f5Add n x h) (f5Add n y g) - F x y) else 0) (5 ^ n)) (5 ^ n) := by
      unfold indH; apply intFinSum_congr (5 ^ n); intro h _; apply intFinSum_congr (5 ^ n); intro g _; cases H h g <;> simp
    rw [hA, hB] at hcs; grind
  have hsum := intFinSum_mono (5 ^ n) (fun x _ => intFinSum_mono (5 ^ n) (fun y _ => hpt x y))
  rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_mul_left (card2D n H) _ (5 ^ n)), intFinSum_mul_left] at hsum
  -- Swap `(x, y)` inside `(h, g)`.
  have hsw : intFinSum (fun x => intFinSum (fun y => intFinSum (fun h => intFinSum (fun g =>
        if H h g then (F (f5Add n x h) (f5Add n y g) - F x y) * (F (f5Add n x h) (f5Add n y g) - F x y) else 0) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D n F h g else 0) (5 ^ n)) (5 ^ n) := by
    have hsw2 : ∀ x, intFinSum (fun y => intFinSum (fun h => intFinSum (fun g =>
          if H h g then (F (f5Add n x h) (f5Add n y g) - F x y) * (F (f5Add n x h) (f5Add n y g) - F x y) else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        intFinSum (fun h => intFinSum (fun g => intFinSum (fun y =>
          if H h g then (F (f5Add n x h) (f5Add n y g) - F x y) * (F (f5Add n x h) (f5Add n y g) - F x y) else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro x; rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro h _; rw [intFinSum_swap]
    rw [intFinSum_congr (5 ^ n) (fun x _ => hsw2 x), intFinSum_swap]
    apply intFinSum_congr (5 ^ n); intro h _; rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n); intro g _
    cases H h g
    · simp [intFinSum_zero]
    · simp; rfl
  rw [hsw] at hsum; exact hsum

/-- Smoothing by a symmetric set is self-adjoint. -/
theorem m03_2d_subgroup_coset_adjoint_identity (n : Nat) (H : Nat → Nat → Bool) (W F : Nat → Nat → Int)
    (hsymH : ∀ h g, h < 5 ^ n → g < 5 ^ n → H (f5Neg n h) (f5Neg n g) = H h g) :
    inner2D n W (smoothH n H F) = inner2D n F (smoothH n H W) := by
  unfold inner2D smoothH
  rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_congr (5 ^ n) (fun y _ => by
    rw [← intFinSum_mul_left, intFinSum_congr (5 ^ n) (fun h _ => (intFinSum_mul_left (W x y) _ (5 ^ n)).symm)]))]
  have hsw2 : ∀ x, intFinSum (fun y => intFinSum (fun h => intFinSum (fun g =>
        W x y * (if H h g then F (f5Add n x h) (f5Add n y g) else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h => intFinSum (fun g => intFinSum (fun y =>
        W x y * (if H h g then F (f5Add n x h) (f5Add n y g) else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro x; rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro h _; rw [intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) (fun x _ => hsw2 x), intFinSum_swap]
  have hinner : ∀ h, h < 5 ^ n →
      intFinSum (fun x => intFinSum (fun g => intFinSum (fun y =>
        W x y * (if H h g then F (f5Add n x h) (f5Add n y g) else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun g => intFinSum (fun x' => intFinSum (fun y' =>
        F x' y' * (if H (f5Neg n h) (f5Neg n g) then W (f5Add n x' (f5Neg n h)) (f5Add n y' (f5Neg n g)) else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro h hh; rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro g hg
    rw [← intFinSum_f5_translate (fun x => intFinSum (fun y => W x y * (if H h g then F (f5Add n x h) (f5Add n y g) else 0)) (5 ^ n)) n (f5Neg n h)]
    apply intFinSum_congr (5 ^ n); intro x' hx'
    rw [← intFinSum_f5_translate (fun y => W (f5Add n x' (f5Neg n h)) y * (if H h g then F (f5Add n (f5Add n x' (f5Neg n h)) h) (f5Add n y g) else 0)) n (f5Neg n g)]
    apply intFinSum_congr (5 ^ n); intro y' hy'
    have ex : f5Add n (f5Add n x' (f5Neg n h)) h = x' := by rw [f5Add_assoc, f5Add_comm n (f5Neg n h) h, f5Add_neg_self, f5Add_zero_right n x' hx']
    have ey : f5Add n (f5Add n y' (f5Neg n g)) g = y' := by rw [f5Add_assoc, f5Add_comm n (f5Neg n g) g, f5Add_neg_self, f5Add_zero_right n y' hy']
    rw [ex, ey, hsymH h g hh hg]; cases H h g <;> simp <;> grind
  rw [intFinSum_congr (5 ^ n) hinner]
  -- Re-index `h ↦ -h`, `g ↦ -g` via `intFinSum_f5_neg`, then swap `(h, g)` back inside `(x', y')`.
  rw [intFinSum_congr (5 ^ n) (fun h _ => intFinSum_f5_neg (fun g' => intFinSum (fun x' => intFinSum (fun y' =>
        F x' y' * (if H (f5Neg n h) g' then W (f5Add n x' (f5Neg n h)) (f5Add n y' g') else 0)) (5 ^ n)) (5 ^ n)) n)]
  rw [intFinSum_f5_neg (fun h' => intFinSum (fun g' => intFinSum (fun x' => intFinSum (fun y' =>
        F x' y' * (if H h' g' then W (f5Add n x' h') (f5Add n y' g') else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n)) n]
  have hsw_back : ∀ h', intFinSum (fun g' => intFinSum (fun x' => intFinSum (fun y' =>
        F x' y' * (if H h' g' then W (f5Add n x' h') (f5Add n y' g') else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun x' => intFinSum (fun y' => intFinSum (fun g' =>
        F x' y' * (if H h' g' then W (f5Add n x' h') (f5Add n y' g') else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro h'; rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro x' _; rw [intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) (fun h' _ => hsw_back h'), intFinSum_swap]
  apply intFinSum_congr (5 ^ n); intro x' _; rw [intFinSum_swap]
  apply intFinSum_congr (5 ^ n); intro y' _
  rw [intFinSum_congr (5 ^ n) (fun h' _ => intFinSum_mul_left (F x' y') _ (5 ^ n)), intFinSum_mul_left]

/-- Extract a translate with large weight. For subgroup H this is a coset. -/
theorem m03_2d_almost_period_hot_coset_W_extraction (n : Nat) (H : Nat → Nat → Bool) (W F : Nat → Nat → Int) (Δ : Int)
    (hΔ_nn : 0 <= Δ)
    (hF_nn : ∀ x y, x < 5 ^ n → y < 5 ^ n → 0 <= F x y)
    (hsymH : ∀ h g, h < 5 ^ n → g < 5 ^ n → H (f5Neg n h) (f5Neg n g) = H h g)
    (hcorr : 2 * Δ <= card2D n H * inner2D n W F)
    (hsm_err : inner2D n W W * (card2D n H * intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D n F h g else 0) (5 ^ n)) (5 ^ n)) <= Δ * Δ) :
    Δ <= inner2D n F (smoothH n H W) ∧
    ∃ x0 y0, x0 < 5 ^ n ∧ y0 < 5 ^ n ∧
      Δ <= intFinSum (fun x => intFinSum (fun y => F x y) (5 ^ n)) (5 ^ n) * smoothH n H W x0 y0 := by
  -- Bound `|H| * ⟨W, F⟩ - ⟨W, F_H⟩ <= Δ` by Cauchy–Schwarz and the smoothing estimate.
  have hdiff_eq : card2D n H * inner2D n W F - inner2D n W (smoothH n H F) =
      intFinSum (fun x => intFinSum (fun y => W x y * (card2D n H * F x y - smoothH n H F x y)) (5 ^ n)) (5 ^ n) := by
    unfold inner2D
    rw [← intFinSum_mul_left, intFinSum_congr (5 ^ n) (fun x _ => (intFinSum_mul_left (card2D n H) _ (5 ^ n)).symm)]
    have hsub_sum : ∀ (u v : Nat → Int) k, intFinSum u k - intFinSum v k = intFinSum (fun i => u i - v i) k := by
      intro u v k; induction k with | zero => simp [intFinSum] | succ r ih => simp only [intFinSum]; omega
    rw [hsub_sum]; apply intFinSum_congr (5 ^ n); intro x _
    rw [hsub_sum]; apply intFinSum_congr (5 ^ n); intro y _; grind
  have hcs := int_cs_2d W (fun x y => card2D n H * F x y - smoothH n H F x y) (5 ^ n) (5 ^ n)
  rw [← hdiff_eq] at hcs
  have hW_nn : 0 <= inner2D n W W := intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
  have hsm := m03_2d_subgroup_H_smoothing_L2_error n H F
  have herr_sq : (card2D n H * inner2D n W F - inner2D n W (smoothH n H F)) * (card2D n H * inner2D n W F - inner2D n W (smoothH n H F)) <= Δ * Δ :=
    Int.le_trans hcs (Int.le_trans (Int.mul_le_mul_of_nonneg_left hsm hW_nn) hsm_err)
  have herr_le : card2D n H * inner2D n W F - inner2D n W (smoothH n H F) <= Δ := by
    by_cases hle : card2D n H * inner2D n W F - inner2D n W (smoothH n H F) <= Δ
    · exact hle
    · exfalso
      have hgt : Δ < card2D n H * inner2D n W F - inner2D n W (smoothH n H F) := by omega
      have hsq1 := Int.mul_le_mul (Int.le_of_lt hgt) (Int.le_of_lt hgt) hΔ_nn (Int.le_trans hΔ_nn (Int.le_of_lt hgt))
      have hsq2 : Δ * Δ < (card2D n H * inner2D n W F - inner2D n W (smoothH n H F)) * (card2D n H * inner2D n W F - inner2D n W (smoothH n H F)) := by
        have hpos : 0 < card2D n H * inner2D n W F - inner2D n W (smoothH n H F) := by omega
        have a1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hΔ_nn
        have a2 := Int.mul_lt_mul_of_pos_right hgt hpos; omega
      omega
  have hge_Δ : Δ <= inner2D n F (smoothH n H W) := by
    rw [← m03_2d_subgroup_coset_adjoint_identity n H W F hsymH]; omega
  refine ⟨hge_Δ, ?_⟩
  -- Extract a maximum `(x0, y0) ∈ {0..5^n-1}^2` of `smoothH n H W x y`.
  have hex_max1 : ∀ (G : Nat → Int) (K : Nat), 0 < K → ∃ i0, i0 < K ∧ ∀ i, i < K → G i <= G i0 := by
    intro G K; induction K with
    | zero => intro h; omega
    | succ r ih =>
      intro _; cases r with
      | zero =>
        refine ⟨0, by omega, ?_⟩
        intro i hi
        have : i = 0 := by omega
        rw [this]; exact Int.le_refl _
      | succ s' =>
        match ih (by omega) with
        | ⟨i0, hi0, hmax0⟩ =>
          by_cases hcmp : G i0 <= G (s' + 1)
          · refine ⟨s' + 1, by omega, ?_⟩
            intro i hi
            by_cases he : i = s' + 1
            · rw [he]; exact Int.le_refl _
            exact Int.le_trans (hmax0 i (by omega)) hcmp
          · refine ⟨i0, by omega, ?_⟩
            intro i hi
            by_cases he : i = s' + 1
            · rw [he]; omega
            exact hmax0 i (by omega)

  let M : Nat := 5 ^ n
  have hM_pos : 0 < M := Nat.pow_pos (by omega)
  have hMM_pos : 0 < M * M := Nat.mul_pos hM_pos hM_pos
  match hex_max1 (fun idx => smoothH n H W (idx / M) (idx % M)) (M * M) hMM_pos with
  | ⟨idx0, hidx0, hmax⟩ =>
    let x0 := idx0 / M; let y0 := idx0 % M
    have hx0 : x0 < 5 ^ n := (Nat.div_lt_iff_lt_mul hM_pos).mpr hidx0
    have hy0 : y0 < 5 ^ n := Nat.mod_lt idx0 hM_pos
    refine ⟨x0, y0, hx0, hy0, ?_⟩
    have hpt_max : ∀ x y, x < 5 ^ n → y < 5 ^ n → smoothH n H W x y <= smoothH n H W x0 y0 := by
      intro x y hx hy
      have hidx_lt : x * M + y < M * M := by
        have h1 : x + 1 <= M := by omega
        have hm := Nat.mul_le_mul_right M h1; rw [Nat.succ_mul] at hm; omega
      have hdiv : (x * M + y) / M = x := by rw [Nat.mul_comm x M, Nat.add_comm, Nat.add_mul_div_left _ _ hM_pos, Nat.div_eq_of_lt hy, Nat.zero_add]
      have hmod : (x * M + y) % M = y := by rw [Nat.mul_comm x M, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      have hm := hmax (x * M + y) hidx_lt
      rw [hdiv, hmod] at hm; exact hm
    have hub : inner2D n F (smoothH n H W) <= intFinSum (fun x => intFinSum (fun y => F x y) (5 ^ n)) (5 ^ n) * smoothH n H W x0 y0 := by
      unfold inner2D; rw [← intFinSum_mul_right]; apply intFinSum_mono (5 ^ n); intro x hx
      rw [← intFinSum_mul_right]; apply intFinSum_mono (5 ^ n); intro y hy
      exact Int.mul_le_mul_of_nonneg_left (hpt_max x y hx hy) (hF_nn x y hx hy)
    exact Int.le_trans hge_Δ hub

/-- A subgroup of the pairs of base-five words of length n. Values outside
the canonical box are ignored. -/
structure Subgroup2D (n : Nat) (H : Nat → Nat → Bool) : Prop where
  zero : H 0 0 = true
  add : ∀ x y u v, x < 5 ^ n → y < 5 ^ n → u < 5 ^ n → v < 5 ^ n →
    H x y = true → H u v = true → H (f5Add n x u) (f5Add n y v) = true
  neg : ∀ x y, x < 5 ^ n → y < 5 ^ n → H x y = true →
    H (f5Neg n x) (f5Neg n y) = true

/-- Membership in P + P - P - P using the canonical representatives. -/
def fourfold (n : Nat) (P : Nat → Nat → Bool) (h g : Nat) : Prop :=
  ∃ a b c d e f i j,
    a < 5 ^ n ∧ b < 5 ^ n ∧ c < 5 ^ n ∧ d < 5 ^ n ∧
    e < 5 ^ n ∧ f < 5 ^ n ∧ i < 5 ^ n ∧ j < 5 ^ n ∧
    P a b = true ∧ P c d = true ∧ P e f = true ∧ P i j = true ∧
    h = f5Add n (f5Add n a c) (f5Add n (f5Neg n e) (f5Neg n i)) ∧
    g = f5Add n (f5Add n b d) (f5Add n (f5Neg n f) (f5Neg n j))

/-- Transfer the uniform defect estimate on P to a coset of a given H ⊆ 2P − 2P.
Here D is a squared defect. This statement makes no assertion about existence,
size, or codimension of H. -/
theorem coset_transfer_from_fourfold (n : Nat) (H P : Nat → Nat → Bool)
    (W F : Nat → Nat → Int) (Δ D : Int)
    (hH : Subgroup2D n H)
    (hcover : ∀ h g, h < 5 ^ n → g < 5 ^ n → H h g = true → fourfold n P h g)
    (hP : ∀ h g, h < 5 ^ n → g < 5 ^ n → P h g = true → L2_defect2D n F h g <= D)
    (hΔ : 0 <= Δ)
    (hF : ∀ x y, x < 5 ^ n → y < 5 ^ n → 0 <= F x y)
    (hcorr : 2 * Δ <= card2D n H * inner2D n W F)
    (hbudget : inner2D n W W * (card2D n H * (card2D n H * (16 * D))) <= Δ * Δ) :
    Δ <= inner2D n F (smoothH n H W) ∧
    ∃ x0 y0, x0 < 5 ^ n ∧ y0 < 5 ^ n ∧
      Δ <= intFinSum (fun x => intFinSum (fun y => F x y) (5 ^ n)) (5 ^ n) * smoothH n H W x0 y0 := by
  have hsym : ∀ h g, h < 5 ^ n → g < 5 ^ n → H (f5Neg n h) (f5Neg n g) = H h g := by
    intro h g hh hg
    cases he : H h g with
    | false =>
      cases ht : H (f5Neg n h) (f5Neg n g) with
      | false => rfl
      | true =>
        have hb := hH.neg _ _ (f5Neg_lt n h) (f5Neg_lt n g) ht
        rw [f5Neg_neg n h hh, f5Neg_neg n g hg, he] at hb
        contradiction
    | true => exact hH.neg h g hh hg he
  have hdef : ∀ h g, h < 5 ^ n → g < 5 ^ n → H h g = true →
      L2_defect2D n F h g <= 16 * D := by
    intro h g hh hg hin
    obtain ⟨a, b, c, d, e, f, i, j, ha, hb, hc, hd, he, hf, hi, hj,
      hab, hcd, hef, hij, h1, h2⟩ := hcover h g hh hg hin
    rw [h1, h2]
    apply Int.le_trans (m03_2d_fourfold_almost_period_defect n F a b c d e f i j)
    have h₁ := hP a b ha hb hab
    have h₂ := hP c d hc hd hcd
    have h₃ := hP e f he hf hef
    have h₄ := hP i j hi hj hij
    omega
  have htotal : intFinSum (fun h => intFinSum (fun g =>
      if H h g then L2_defect2D n F h g else 0) (5 ^ n)) (5 ^ n) <= card2D n H * (16 * D) := by
    unfold card2D
    rw [← intFinSum_mul_right]
    apply intFinSum_mono
    intro h hh
    rw [← intFinSum_mul_right]
    apply intFinSum_mono
    intro g hg
    cases he : H h g with
    | false => simp
    | true => simpa using hdef h g hh hg he
  have hcard : 0 <= card2D n H := by
    apply intFinSum_nonneg
    intro h _
    apply intFinSum_nonneg
    intro g _
    cases H h g <;> simp
  have hW : 0 <= inner2D n W W :=
    intFinSum_nonneg _ (fun _ _ => intFinSum_nonneg _ (fun _ _ => int_sq_nonneg _))
  apply m03_2d_almost_period_hot_coset_W_extraction n H W F Δ hΔ hF hsym hcorr
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_left htotal hcard) hW) hbudget

end Erdos142.M03_2D_AlmostPeriodMassTransfer

/-! ### Axiom checks -/
#print axioms Erdos142.M03_2D_AlmostPeriodMassTransfer.m03_2d_fourfold_almost_period_defect
#print axioms Erdos142.M03_2D_AlmostPeriodMassTransfer.m03_2d_subgroup_H_smoothing_L2_error
#print axioms Erdos142.M03_2D_AlmostPeriodMassTransfer.m03_2d_subgroup_coset_adjoint_identity
#print axioms Erdos142.M03_2D_AlmostPeriodMassTransfer.m03_2d_almost_period_hot_coset_W_extraction
#print axioms Erdos142.M03_2D_AlmostPeriodMassTransfer.coset_transfer_from_fourfold
