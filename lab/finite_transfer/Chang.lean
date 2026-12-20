/-
Integer moment and correlation inequalities for bounded, centered
coordinates on a finite product alphabet. Adapted from A. S. Donahue's
Gemini-assisted iteration 134 draft (module 129). The proof of the
moment bound below uses a coordinate difference argument.
-/

namespace Erdos142.M04AllQKhintchineChang

/-! ### Finite sums and weighted Cauchy–Schwarz -/

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0 | k + 1 => intFinSum f k + f k

theorem intFinSum_congr {f g : Nat → Int} : ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl | k + 1, h => by simp only [intFinSum]; rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intFinSum_zero : ∀ k, intFinSum (fun _ => (0 : Int)) k = 0
  | 0 => rfl | k + 1 => by simp [intFinSum, intFinSum_zero k]

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum] | k + 1 => by simp only [intFinSum]; rw [intFinSum_const c k]; push_cast; grind

theorem intFinSum_add (f g : Nat → Int) : ∀ k, intFinSum (fun i => f i + g i) k = intFinSum f k + intFinSum g k
  | 0 => by simp [intFinSum] | k + 1 => by simp only [intFinSum]; rw [intFinSum_add f g k]; omega

theorem intFinSum_neg (f : Nat → Int) : ∀ k, intFinSum (fun i => - f i) k = - intFinSum f k
  | 0 => by simp [intFinSum] | k + 1 => by simp only [intFinSum]; rw [intFinSum_neg f k]; omega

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

/-- Split a finite sum into residue classes with a common outer range. -/

theorem intFinSum_baseq_split (q : Nat) (f : Nat → Int) :
    ∀ m, intFinSum f (q * m) = intFinSum (fun r => intFinSum (fun k => f (r + q * k)) m) q
  | 0 => by simp [intFinSum, intFinSum_zero]
  | m + 1 => by
    have hs : ∀ t, intFinSum f (q * m + t) = intFinSum f (q * m) + intFinSum (fun r => f (r + q * m)) t := by
      intro t; induction t with
      | zero => simp [intFinSum]
      | succ s ih =>
        have he : q * m + (s + 1) = (q * m + s) + 1 := by omega
        rw [he]; simp only [intFinSum]; rw [ih, Nat.add_comm s (q * m)]; omega
    rw [Nat.mul_succ, hs q, intFinSum_baseq_split q f m, ← intFinSum_add]
    apply intFinSum_congr q; intro r _; simp [intFinSum]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 := Int.mul_nonneg hn hn
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using h1

theorem int_even_pow_nonneg (x : Int) : ∀ p : Nat, 0 <= x ^ (2 * p)
  | 0 => by simp
  | p + 1 => by
    have h2 : 2 * (p + 1) = 2 * p + 2 := by omega
    rw [h2, Int.pow_add, Int.pow_succ, Int.pow_one]
    exact Int.mul_nonneg (int_even_pow_nonneg x p) (int_sq_nonneg x)

theorem int_even_pow_mono_sq {a b : Int} (h : a * a <= b * b) : ∀ p : Nat, a ^ (2 * p) <= b ^ (2 * p)
  | 0 => by simp
  | p + 1 => by
    have h2 : 2 * (p + 1) = 2 * p + 2 := by omega
    rw [h2, Int.pow_add, Int.pow_add, Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]
    exact Int.mul_le_mul (int_even_pow_mono_sq h p) h (int_sq_nonneg a) (int_even_pow_nonneg b p)

theorem int_pow_mono_nonneg {a b : Int} (ha : 0 <= a) (hab : a <= b) : ∀ k : Nat, a ^ k <= b ^ k
  | 0 => by simp
  | k + 1 => by rw [Int.pow_succ, Int.pow_succ]; exact Int.mul_le_mul (int_pow_mono_nonneg ha hab k) hab ha (Int.pow_nonneg (Int.le_trans ha hab))

theorem int_pow_strict_mono_nonneg {a b : Int} (ha : 0 <= a) (hab : a < b) : ∀ p : Nat, 1 <= p → a ^ p < b ^ p
  | 0, hp => by omega
  | 1, _ => by rw [Int.pow_one, Int.pow_one]; exact hab
  | p + 2, _ => by
    have ih := int_pow_strict_mono_nonneg ha hab (p + 1) (by omega)
    rw [Int.pow_succ a (p+1), Int.pow_succ b (p+1)]
    have hb_pos : 0 < b := by omega
    have h1 : a ^ (p + 1) * a <= a ^ (p + 1) * b := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hab) (Int.pow_nonneg ha)
    have h2 : a ^ (p + 1) * b < b ^ (p + 1) * b := Int.mul_lt_mul_of_pos_right ih hb_pos
    exact Int.lt_of_le_of_lt h1 h2

theorem int_weighted_cs_1d (w a b : Nat → Int) (m : Nat) (hw : ∀ i, i < m → 0 <= w i) :
    (intFinSum (fun i => w i * (a i * b i)) m) * (intFinSum (fun i => w i * (a i * b i)) m) <=
    (intFinSum (fun i => w i * (a i * a i)) m) * (intFinSum (fun i => w i * (b i * b i)) m) := by
  let S := intFinSum (fun i => w i * (a i * b i)) m
  let A := intFinSum (fun i => w i * (a i * a i)) m
  let B := intFinSum (fun i => w i * (b i * b i)) m
  have hA : 0 <= A := intFinSum_nonneg m (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg _))
  have hB : 0 <= B := intFinSum_nonneg m (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s; have hnn := intFinSum_nonneg m (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg (t * a i + s * b i)))
    have he : intFinSum (fun i => w i * ((t * a i + s * b i) * (t * a i + s * b i))) m = (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      rw [intFinSum_congr m (fun i _ => by grind : ∀ i, i < m → w i * ((t * a i + s * b i) * (t * a i + s * b i)) =
            (t * t) * (w i * (a i * a i)) + 2 * (t * s) * (w i * (a i * b i)) + (s * s) * (w i * (b i * b i))),
          intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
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

/-! ### Centered Jensen inequality -/
theorem int_even_pow_tangent_convex (a b : Int) :
    ∀ p : Nat, b ^ (2 * p + 2) + ((2 * p + 2 : Nat) : Int) * (b ^ (2 * p + 1)) * (a - b) <= a ^ (2 * p + 2)
  | 0 => by have := int_sq_nonneg (a - b); simp [Int.pow_succ]; grind
  | p + 1 => by
    have ih := int_even_pow_tangent_convex a b p
    have hmul := Int.mul_le_mul_of_nonneg_left ih (int_sq_nonneg b)
    have hrem : 0 <= (a * a - b * b) * (a ^ (2 * p + 2) - b ^ (2 * p + 2)) + (b ^ (2 * p + 2)) * ((a - b) * (a - b)) := by
      have h1 : 0 <= (a * a - b * b) * (a ^ (2 * p + 2) - b ^ (2 * p + 2)) := by
        match Int.le_total (a * a) (b * b) with
        | Or.inl hle =>
          have hp := int_even_pow_mono_sq hle (p + 1)
          have h1' : 0 <= b * b - a * a := by omega
          have h2' : 0 <= b ^ (2 * p + 2) - a ^ (2 * p + 2) := by
            have e : 2 * (p + 1) = 2 * p + 2 := by omega
            rw [e] at hp; omega
          have hm := Int.mul_nonneg h1' h2'; grind
        | Or.inr hge =>
          have hp := int_even_pow_mono_sq hge (p + 1)
          have h1' : 0 <= a * a - b * b := by omega
          have h2' : 0 <= a ^ (2 * p + 2) - b ^ (2 * p + 2) := by
            have e : 2 * (p + 1) = 2 * p + 2 := by omega
            rw [e] at hp; omega
          exact Int.mul_nonneg h1' h2'
      have h2 : 0 <= (b ^ (2 * p + 2)) * ((a - b) * (a - b)) := by
        have e : 2 * (p + 1) = 2 * p + 2 := by omega
        exact Int.mul_nonneg (by rw [← e]; exact int_even_pow_nonneg b (p + 1)) (int_sq_nonneg (a - b))
      omega
    have ha4 : a ^ (2 * (p + 1) + 2) = (a * a) * a ^ (2 * p + 2) := by
      have e : 2 * (p + 1) + 2 = (2 * p + 2) + 2 := by omega
      rw [e, Int.pow_add, Int.pow_succ _ 1, Int.pow_one]; grind
    have hb4 : b ^ (2 * (p + 1) + 2) = (b * b) * b ^ (2 * p + 2) := by
      have e : 2 * (p + 1) + 2 = (2 * p + 2) + 2 := by omega
      rw [e, Int.pow_add, Int.pow_succ _ 1, Int.pow_one]; grind
    have hb3 : b ^ (2 * (p + 1) + 1) = (b * b) * b ^ (2 * p + 1) := by
      have e : 2 * (p + 1) + 1 = (2 * p + 1) + 2 := by omega
      rw [e, Int.pow_add, Int.pow_succ _ 1, Int.pow_one]; grind
    have hb2 : b ^ (2 * p + 2) = b * b ^ (2 * p + 1) := by rw [Int.pow_succ]; grind
    rw [ha4, hb4, hb3]
    push_cast at hmul ⊢
    rw [hb2] at hmul hrem ⊢
    grind

/-- Symmetrization by an independent centered digit for any even power. -/

theorem zq_symmetrization_jensen_all_p (q : Nat) (X : Int) (Y : Nat → Int) (hzero : intFinSum Y q = 0) (r p : Nat) :
    (q : Int) * (X + Y r) ^ (2 * p) <= intFinSum (fun s => (X + Y r - Y s) ^ (2 * p)) q := by
  cases p with
  | zero => simp [intFinSum_const]
  | succ k =>
    have e2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [e2]
    let b := X + Y r
    have hpt : ∀ s, s < q → b ^ (2 * k + 2) + ((2 * k + 2 : Nat) : Int) * (b ^ (2 * k + 1)) * (- Y s) <= (b - Y s) ^ (2 * k + 2) := by
      intro s _; have h := int_even_pow_tangent_convex (b - Y s) b k
      have hd : (b - Y s) - b = - Y s := by omega
      rw [hd] at h; exact h
    have hsum := intFinSum_mono q hpt
    rw [intFinSum_add, intFinSum_const, intFinSum_mul_left, intFinSum_neg, hzero] at hsum; simp at hsum; exact hsum

def oddDF : Nat → Nat
  | 0 => 1 | p + 1 => (2 * p + 1) * oddDF p

theorem oddDF_pos : ∀ p, 0 < oddDF p
  | 0 => by simp [oddDF] | p + 1 => Nat.mul_pos (by omega) (oddDF_pos p)

theorem oddDF_le_two_p_pow_p : ∀ p : Nat, 1 <= p → oddDF p <= (2 * p) ^ p
  | 0, h => by omega | 1, _ => by decide
  | p + 2, _ => by
    have ih := oddDF_le_two_p_pow_p (p + 1) (by omega)
    have hpow_mono : ∀ a b k : Nat, a <= b → a ^ k <= b ^ k := by
      intro a b k hab; induction k with | zero => simp | succ r ihr => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihr hab
    have h1 := Nat.le_trans ih (hpow_mono (2 * (p + 1)) (2 * (p + 2)) (p + 1) (by omega))
    unfold oddDF; rw [Nat.pow_succ (2 * (p + 2)) (p + 1)]
    have hm := Nat.mul_le_mul (by omega : 2 * (p + 1) + 1 <= 2 * (p + 2)) h1; grind

/-! ### Odd powers and the contribution of a single coordinate -/

/-- Telescope the difference of two powers, bounding every factor by M. -/
private theorem power_diff (a b : Int) (M : Nat)
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) (k : Nat) :
    (a^(k+1) - b^(k+1)).natAbs ≤ (k+1) * (a-b).natAbs * M^k := by
  induction k with
  | zero => simp [Int.pow_one]
  | succ k ih =>
    have he : a^(k+2) - b^(k+2) = (a^(k+1) - b^(k+1)) * a + b^(k+1) * (a-b) := by
      rw [Int.pow_succ a (k+1), Int.pow_succ b (k+1)]
      grind
    rw [he]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul ih ha)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb (k+1))))
    rw [Nat.pow_succ]
    grind

private theorem abs_le (x B : Int) (h : -B ≤ x ∧ x ≤ B) :
    (x.natAbs : Int) ≤ B := by
  have := Int.natAbs_eq x
  omega

private theorem odd_diff (a b : Int) (p : Nat) :
    ((a^(2*p+1) - b^(2*p+1)).natAbs : Int) ≤
    ((2*p+1 : Nat) : Int) * ((a-b).natAbs : Int) * (a^(2*p)+b^(2*p)) := by
  let m := max a.natAbs b.natAbs
  have h := Int.ofNat_le.mpr (power_diff a b m (Nat.le_max_left _ _) (Nat.le_max_right _ _) (2*p))
  have h1 : m^(2*p) ≤ a.natAbs^(2*p)+b.natAbs^(2*p) := by
    unfold m
    cases Nat.le_total a.natAbs b.natAbs with
    | inl he => rw [Nat.max_eq_right he]; omega
    | inr he => rw [Nat.max_eq_left he]; omega
  apply Int.le_trans h
  rw [Int.natCast_mul, Int.natCast_mul]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg (by omega) (by omega))
  apply Int.le_trans (Int.ofNat_le.mpr h1)
  rw [Int.natCast_add, ← Int.natAbs_pow, ← Int.natAbs_pow,
      Int.natAbs_of_nonneg (int_even_pow_nonneg a p), Int.natAbs_of_nonneg (int_even_pow_nonneg b p)]
  exact Int.le_refl _

private theorem pair_bound (X y z B : Int) (p : Nat) (hB : 0 ≤ B)
    (hy : -B ≤ y ∧ y ≤ B) (hz : -B ≤ z ∧ z ≤ B) :
    y * ((X+y)^(2*p+1) - (X+z)^(2*p+1)) ≤
      (2 * ((2*p+1 : Nat) : Int) * (B*B)) * ((X+y)^(2*p)+(X+z)^(2*p)) := by
  have hd : (((X+y)-(X+z)).natAbs : Int) ≤ 2*B := abs_le _ _ (by omega)
  have hs := odd_diff (X+y) (X+z) p
  have hr := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_left hd (by omega : (0 : Int) ≤ ((2*p+1 : Nat) : Int)))
    (Int.add_nonneg (int_even_pow_nonneg (X+y) p) (int_even_pow_nonneg (X+z) p))
  apply Int.le_trans Int.le_natAbs
  rw [Int.natAbs_mul, Int.natCast_mul]
  apply Int.le_trans (Int.mul_le_mul (abs_le y B hy) (Int.le_trans hs hr) (by omega) hB)
  apply Int.le_of_eq
  grind

private theorem coordinate_bound (q : Nat) (hq : 0 < q)
    (X B : Int) (p : Nat) (Y : Nat → Int) (hB : 0 ≤ B)
    (hz : intFinSum Y q = 0) (hb : ∀ r, r < q → -B ≤ Y r ∧ Y r ≤ B) :
    intFinSum (fun r => Y r * (X + Y r)^(2*p+1)) q ≤
      (4 * ((2*p+1 : Nat) : Int) * (B*B)) * intFinSum (fun r => (X+Y r)^(2*p)) q := by
  let A := fun r => (X+Y r)^(2*p+1)
  let D := fun r => (X+Y r)^(2*p)
  let c := 2 * ((2*p+1 : Nat) : Int) * (B*B)
  have hsum : ∀ s, s < q →
      intFinSum (fun r => Y r * A r) q ≤
      c * (intFinSum D q + (q : Int) * D s) := by
    intro s hs
    have h : ∀ r, r < q →
        Y r * A r + -(Y r * A s) ≤ c * (D r + D s) := by
      intro r hr
      rw [← Int.sub_eq_add_neg, ← Int.mul_sub]
      exact pair_bound X (Y r) (Y s) B p hB (hb r hr) (hb s hs)
    have h' := intFinSum_mono q h
    rw [intFinSum_add, intFinSum_neg, intFinSum_mul_right, hz,
        Int.zero_mul, Int.neg_zero, Int.add_zero, intFinSum_mul_left,
        intFinSum_add, intFinSum_const] at h'
    exact h'
  have h := intFinSum_mono q hsum
  rw [intFinSum_const, intFinSum_mul_left, intFinSum_add, intFinSum_const,
      intFinSum_mul_left] at h
  apply Int.le_of_mul_le_mul_left _ (by omega : (0 : Int) < q)
  apply Int.le_trans h
  apply Int.le_of_eq
  unfold c D
  grind

def S_coordQ (q : Nat) (g : Nat → Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | d + 1, v => g 0 (v % q) + S_coordQ q (fun j => g (j + 1)) d (v / q)

private theorem split_coord (q : Nat) (hq : 0 < q) (d : Nat)
    (g : Nat → Nat → Int) (f : Int → Int) :
    intFinSum (fun v => f (S_coordQ q g (d+1) v)) (q^(d+1)) =
    intFinSum (fun r => intFinSum (fun u => f (g 0 r + S_coordQ q (fun j => g (j+1)) d u))
      (q^d)) q := by
  rw [Nat.pow_succ, Nat.mul_comm, intFinSum_baseq_split]
  apply intFinSum_congr
  intro r hr
  apply intFinSum_congr
  intro u _
  rw [S_coordQ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, Nat.zero_add]

/-- Each centered coordinate contributes at most a fixed multiple of the
preceding even moment. The offset allows induction over the remaining digits. -/
theorem coordinate_recurrence (q : Nat) (hq : 0 < q) (B : Int) (hB : 0 ≤ B) (p d : Nat)
    (g : Nat → Nat → Int) (hz : ∀ j, j < d → intFinSum (g j) q = 0)
    (hb : ∀ j r, j < d → r < q → -B ≤ g j r ∧ g j r ≤ B) (X : Int) :
    intFinSum (fun v => S_coordQ q g d v * (X + S_coordQ q g d v)^(2*p+1)) (q^d) ≤
      (d : Int) * (4 * ((2*p+1 : Nat) : Int) * (B*B)) *
        intFinSum (fun v => (X + S_coordQ q g d v)^(2*p)) (q^d) := by
  induction d generalizing g X with
  | zero => simp [S_coordQ, intFinSum_zero]
  | succ d ih =>
    let t := fun j => g (j+1)
    let Y := g 0
    let T := S_coordQ q t d
    let c := 4 * ((2*p+1 : Nat) : Int) * (B*B)
    let L := fun r u => (X + (Y r + T u))^(2*p+1)
    let D := fun r u => (X + (Y r + T u))^(2*p)
    let V := intFinSum (fun r => intFinSum (D r) (q^d)) q
    have htail : intFinSum (fun r => intFinSum (fun u => T u * L r u) (q^d)) q ≤
        (d : Int) * c * V := by
      unfold V
      rw [← intFinSum_mul_left]
      apply intFinSum_mono
      intro r _
      have he := ih t (fun j hj => hz (j+1) (by omega))
        (fun j a hj ha => hb (j+1) a (by omega) ha) (X+Y r)
      simp only [Int.add_assoc] at he
      exact he
    have hhead : intFinSum (fun r => intFinSum (fun u => Y r * L r u) (q^d)) q ≤ c * V := by
      unfold V D
      rw [intFinSum_swap, intFinSum_swap (fun r u => (X + (Y r + T u))^(2*p)),
        ← intFinSum_mul_left]
      apply intFinSum_mono
      intro u _
      have he := coordinate_bound q hq (X+T u) B p Y hB (hz 0 (by omega))
        (fun r hr => hb 0 r (by omega) hr)
      have e : ∀ a : Int, X + T u + a = X + (a + T u) := by intros; omega
      simp only [e] at he
      exact he
    rw [split_coord q hq d g (fun s => s * (X+s)^(2*p+1)),
        split_coord q hq d g (fun s => (X+s)^(2*p))]
    change intFinSum (fun r => intFinSum (fun u => (Y r + T u) * L r u) (q^d)) q ≤
      ((d+1 : Nat) : Int) * c * V
    simp only [Int.add_mul, intFinSum_add]
    apply Int.le_trans (Int.add_le_add hhead htail)
    apply Int.le_of_eq
    push_cast
    grind

/-- Even moments of a sum of independent centered bounded coordinates. -/

theorem zq_khintchine_subgaussian_all_q_all_p (q : Nat) (hq : 0 < q) (B : Int) (hB_nn : 0 <= B) :
    ∀ d : Nat, ∀ g : Nat → Nat → Int,
      (∀ j, j < d → intFinSum (g j) q = 0) →
      (∀ j r, j < d → r < q → -B <= g j r ∧ g j r <= B) →
      ∀ p : Nat,
        intFinSum (fun v => (S_coordQ q g d v) ^ (2 * p)) (q ^ d) <=
        ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) := by
  intro d g hz hb p
  induction p with
  | zero => simp [intFinSum_const, oddDF]
  | succ p ih =>
    have hr := coordinate_recurrence q hq B hB_nn p d g hz hb 0
    simp only [Int.zero_add] at hr
    have he : ∀ a : Int, a^(2*(p+1)) = a * a^(2*p+1) := by
      intro a
      rw [show 2*(p+1) = 2*p+1+1 by omega, Int.pow_succ, Int.mul_comm]
    simp only [he]
    apply Int.le_trans hr
    have hnn : 0 ≤ (d : Int) * (4 * ((2*p+1 : Nat) : Int) * (B*B)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (int_sq_nonneg B))
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left ih hnn)
    apply Int.le_of_eq
    rw [oddDF, Int.natCast_mul, Int.pow_succ]
    ac_rfl

theorem int_weighted_pow2_holder_all_k (M : Nat) (m : Nat → Int) (C : Int)
    (hm_nn : ∀ i, i < M → 0 <= m i) (hm_ub : ∀ i, i < M → m i <= C) :
    ∀ k : Nat, 1 <= k → ∀ S : Nat → Int,
      (intFinSum (fun i => m i * S i) M) ^ (2 ^ k) <=
      C * (intFinSum m M) ^ (2 ^ k - 1) * intFinSum (fun i => (S i) ^ (2 ^ k)) M
  | 0, hk, _ => by omega
  | 1, _, S => by
    have hcs := int_weighted_cs_1d m (fun _ => 1) S M hm_nn
    rw [intFinSum_congr M (fun _ _ => by grind : ∀ i, i < M → m i * (1 * S i) = m i * S i),
        intFinSum_congr M (fun _ _ => by grind : ∀ i, i < M → m i * (1 * 1) = m i)] at hcs
    have hC : intFinSum (fun i => m i * (S i * S i)) M <= C * intFinSum (fun i => S i * S i) M := by
      rw [← intFinSum_mul_left]; apply intFinSum_mono M; intro i hi; exact Int.mul_le_mul_of_nonneg_right (hm_ub i hi) (int_sq_nonneg (S i))
    have hprod := Int.mul_le_mul_of_nonneg_left hC (intFinSum_nonneg M hm_nn)
    have hpow2 : ∀ u : Int, u ^ (2 ^ 1) = u * u := fun u => by simp [Int.pow_succ]
    rw [hpow2, intFinSum_congr M (fun i _ => hpow2 (S i))]; simp only [Nat.pow_one]; grind
  | k + 2, _, S => by
    have hcs := int_weighted_cs_1d m (fun _ => 1) S M hm_nn
    rw [intFinSum_congr M (fun _ _ => by grind : ∀ i, i < M → m i * (1 * S i) = m i * S i),
        intFinSum_congr M (fun _ _ => by grind : ∀ i, i < M → m i * (1 * 1) = m i)] at hcs
    have hpow_step := int_pow_mono_nonneg (int_sq_nonneg _) hcs (2 ^ (k + 1))
    have hih := int_weighted_pow2_holder_all_k M m C hm_nn hm_ub (k + 1) (by omega) (fun i => S i * S i)
    have hL : (intFinSum (fun i => m i * S i) M * intFinSum (fun i => m i * S i) M) ^ (2 ^ (k + 1)) = (intFinSum (fun i => m i * S i) M) ^ (2 ^ (k + 2)) := by
      have he : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [he, Int.pow_mul]; simp [Int.pow_succ]
    rw [hL, Int.mul_pow] at hpow_step
    have hcomb := Int.le_trans hpow_step (Int.mul_le_mul_of_nonneg_left hih (Int.pow_nonneg (intFinSum_nonneg M hm_nn)))
    have hexp_m : (intFinSum m M) ^ (2 ^ (k + 1)) * (intFinSum m M) ^ (2 ^ (k + 1) - 1) = (intFinSum m M) ^ (2 ^ (k + 2) - 1) := by
      rw [← Int.pow_add]
      congr 1
      have hp : 1 <= 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.pow_succ 2 (k + 1)]
      omega
    have hS_pow : intFinSum (fun i => (S i * S i) ^ (2 ^ (k + 1))) M = intFinSum (fun i => (S i) ^ (2 ^ (k + 2))) M := by
      apply intFinSum_congr M; intro i _; have he : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [he, Int.pow_mul]; simp [Int.pow_succ]
    rw [hS_pow] at hcomb
    rw [← hexp_m]
    exact Int.le_trans hcomb (Int.le_of_eq (by ac_rfl))

/-- A correlation bound for a weighted product alphabet. The hypotheses
contain no assertion that a Fourier spectrum has this representation. -/

theorem m04_all_q_chang_polylog_linear_cap (q d k : Nat) (hq : 0 < q) (hd : 1 <= d) (hk : 1 <= k)
    (m : Nat → Int) (g : Nat → Nat → Int) (C K B η_num Δ : Int)
    (hC_nn : 0 <= C) (hB_nn : 0 <= B) (hη_nn : 0 <= η_num)
    (hm_nn : ∀ v, v < q ^ d → 0 <= m v) (hm_ub : ∀ v, v < q ^ d → m v <= C)
    (hMA_pos : 0 < intFinSum m (q ^ d))
    (hzero : ∀ j, j < d → intFinSum (g j) q = 0)
    (hbnd : ∀ j r, j < d → r < q → -B <= g j r ∧ g j r <= B)
    (hΔ_lb : (d : Int) * η_num * intFinSum m (q ^ d) <= Δ)
    (hcorr : Δ <= intFinSum (fun v => m v * S_coordQ q g d v) (q ^ d))
    (hdens : C * ((q ^ d : Nat) : Int) <= K * intFinSum m (q ^ d))
    (hK_pow : K <= ((2 ^ (2 ^ (k - 1)) : Nat) : Int)) :
    let p := 2 ^ (k - 1)
    let MA := intFinSum m (q ^ d)
    Δ ^ (2 * p) <= C * MA ^ (2 * p - 1) * ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) ∧
    (d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B) := by
  intro p MA
  have hp : 1 <= p := Nat.one_le_pow _ _ (by omega)
  have h2p : 2 * p = 2 ^ k := by unfold p; cases k with | zero => omega | succ r => simp [Nat.pow_succ]; omega
  have hΔ_nn : 0 <= Δ := Int.le_trans (Int.mul_nonneg (Int.mul_nonneg (by omega) hη_nn) (Int.le_of_lt hMA_pos)) hΔ_lb
  have hchang : Δ ^ (2 * p) <= C * MA ^ (2 * p - 1) * ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) := by
    have hpowΔ := int_pow_mono_nonneg hΔ_nn hcorr (2 * p)
    have hhold := int_weighted_pow2_holder_all_k (q ^ d) m C hm_nn hm_ub k hk (S_coordQ q g d)
    rw [← h2p] at hhold
    have hkhin := zq_khintchine_subgaussian_all_q_all_p q hq B hB_nn d g hzero hbnd p
    have hm := Int.mul_le_mul_of_nonneg_left hkhin (Int.mul_nonneg hC_nn (Int.pow_nonneg (m := 2 * p - 1) (Int.le_of_lt hMA_pos)))
    have hstep := Int.le_trans (Int.le_trans hpowΔ hhold) hm
    exact Int.le_trans hstep (Int.le_of_eq (by unfold MA; ac_rfl))
  refine ⟨hchang, ?_⟩
  have hd_pos : (0 : Int) < (d : Int) := by omega
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have hLHS_nn : 0 <= (d : Int) * η_num * MA := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hd_pos) hη_nn) (Int.le_of_lt hMA_pos)
  have h1 := Int.le_trans (int_pow_mono_nonneg hLHS_nn hΔ_lb (2 * p)) hchang
  have hK_le : C * ((q ^ d : Nat) : Int) <= ((2 ^ p : Nat) : Int) * MA := Int.le_trans hdens (Int.mul_le_mul_of_nonneg_right hK_pow (Int.le_of_lt hMA_pos))
  have hod_le : ((oddDF p : Nat) : Int) <= (2 * (p : Int)) ^ p := by
    have h := Int.ofNat_le.mpr (oddDF_le_two_p_pow_p p hp); push_cast at h; exact h
  have hrest_nn : 0 <= MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (Int.le_of_lt hMA_pos)) (by omega))
      (Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hd_pos)) (int_sq_nonneg B)))
  have h2 : C * MA ^ (2 * p - 1) * ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) <=
            ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) := by
    have hre1 : C * MA ^ (2 * p - 1) * ((q ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) =
                (C * ((q ^ d : Nat) : Int)) * (MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)) := by grind
    rw [hre1]; have ha := Int.mul_le_mul_of_nonneg_right hK_le hrest_nn
    have hMA_exp : MA * MA ^ (2 * p - 1) = MA ^ (2 * p) := by
      rw [Int.mul_comm, ← Int.pow_succ, show (2*p-1).succ = 2*p by omega]
    have hb : ((2 ^ p : Nat) : Int) * MA * (MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)) <=
              ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) := by
      have hre2 : ((2 ^ p : Nat) : Int) * MA * (MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)) =
                  (((2 ^ p : Nat) : Int) * MA ^ (2 * p) * ((4 * (d : Int) * (B * B)) ^ p)) * ((oddDF p : Nat) : Int) := by rw [← hMA_exp]; grind
      have hre3 : ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) =
                  (((2 ^ p : Nat) : Int) * MA ^ (2 * p) * ((4 * (d : Int) * (B * B)) ^ p)) * ((2 * (p : Int)) ^ p) := by grind
      rw [hre2, hre3]
      exact Int.mul_le_mul_of_nonneg_left hod_le (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (Int.le_of_lt hMA_pos)))
        (Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hd_pos)) (int_sq_nonneg B))))
    exact Int.le_trans ha hb
  have h3 := Int.le_trans h1 h2
  have hL_rew : ((d : Int) * η_num * MA) ^ (2 * p) = (MA ^ (2 * p) * (d : Int) ^ p) * ((d : Int) * (η_num * η_num)) ^ p := by
    have hsq : ((d : Int) * η_num * MA) ^ (2 * p) = (((d : Int) * η_num * MA) * ((d : Int) * η_num * MA)) ^ p := by rw [Int.pow_mul]; simp [Int.pow_succ]
    have hma2 : MA ^ (2 * p) = (MA * MA) ^ p := by rw [Int.pow_mul]; simp [Int.pow_succ]
    rw [hsq, hma2, ← Int.mul_pow, ← Int.mul_pow]; congr 1; grind
  have hR_rew : ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) =
                (MA ^ (2 * p) * (d : Int) ^ p) * (16 * (p : Int) * (B * B)) ^ p := by
    have h2p' : ((2 ^ p : Nat) : Int) = (2 : Int) ^ p := by push_cast; rfl
    rw [h2p']
    have hprod1 : (2 : Int) ^ p * ((2 * (p : Int)) ^ p * (4 * (d : Int) * (B * B)) ^ p) = ((d : Int) * (16 * (p : Int) * (B * B))) ^ p := by
      rw [← Int.mul_pow, ← Int.mul_pow]; congr 1; grind
    rw [Int.mul_pow (a := (d : Int)) (b := (16 * (p : Int) * (B * B))) (n := p)] at hprod1
    rw [Int.mul_assoc (MA ^ (2 * p)), ← hprod1]
    ac_rfl
  rw [hL_rew, hR_rew] at h3
  have hpos_fac : 0 < MA ^ (2 * p) * (d : Int) ^ p := Int.mul_pos (Int.pow_pos hMA_pos) (Int.pow_pos hd_pos)
  have hpow_le : ((d : Int) * (η_num * η_num)) ^ p <= (16 * (p : Int) * (B * B)) ^ p := by
    by_cases hle : ((d : Int) * (η_num * η_num)) ^ p <= (16 * (p : Int) * (B * B)) ^ p
    · exact hle
    · exfalso; have := Int.mul_lt_mul_of_pos_left (by omega : (16 * (p : Int) * (B * B)) ^ p < ((d : Int) * (η_num * η_num)) ^ p) hpos_fac; omega
  by_cases hfin : (d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B)
  · exact hfin
  · exfalso
    have hR_nn : 0 <= 16 * (p : Int) * (B * B) := Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hp_pos)) (int_sq_nonneg B)
    have hlt := int_pow_strict_mono_nonneg hR_nn (by omega : 16 * (p : Int) * (B * B) < (d : Int) * (η_num * η_num)) p hp; omega

/-- The dimension estimate for an alphabet of size seven. -/
theorem m04_f7d_chang_polylog_codim_cap (d k : Nat) (hd : 1 <= d) (hk : 1 <= k)
    (m : Nat → Int) (g : Nat → Nat → Int) (C K B η_num Δ : Int)
    (hC_nn : 0 <= C) (hB_nn : 0 <= B) (hη_nn : 0 <= η_num)
    (hm_nn : ∀ v, v < 7 ^ d → 0 <= m v) (hm_ub : ∀ v, v < 7 ^ d → m v <= C)
    (hMA_pos : 0 < intFinSum m (7 ^ d))
    (hzero : ∀ j, j < d → intFinSum (g j) 7 = 0)
    (hbnd : ∀ j r, j < d → r < 7 → -B <= g j r ∧ g j r <= B)
    (hΔ_lb : (d : Int) * η_num * intFinSum m (7 ^ d) <= Δ)
    (hcorr : Δ <= intFinSum (fun v => m v * S_coordQ 7 g d v) (7 ^ d))
    (hdens : C * ((7 ^ d : Nat) : Int) <= K * intFinSum m (7 ^ d))
    (hK_pow : K <= ((2 ^ (2 ^ (k - 1)) : Nat) : Int)) :
    (d : Int) * (η_num * η_num) <= 16 * ((2 ^ (k - 1) : Nat) : Int) * (B * B) :=
  (m04_all_q_chang_polylog_linear_cap 7 d k (by omega) hd hk m g C K B η_num Δ hC_nn hB_nn hη_nn hm_nn hm_ub hMA_pos hzero hbnd hΔ_lb hcorr hdens hK_pow).2
end Erdos142.M04AllQKhintchineChang

/-! ### Axiom checks -/
#print axioms Erdos142.M04AllQKhintchineChang.zq_symmetrization_jensen_all_p
#print axioms Erdos142.M04AllQKhintchineChang.zq_khintchine_subgaussian_all_q_all_p
#print axioms Erdos142.M04AllQKhintchineChang.m04_all_q_chang_polylog_linear_cap
#print axioms Erdos142.M04AllQKhintchineChang.m04_f7d_chang_polylog_codim_cap
