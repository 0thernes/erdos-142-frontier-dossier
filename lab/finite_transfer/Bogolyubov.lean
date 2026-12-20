import Transfer
/- Integer Fourier estimates for a product of two base-five vector spaces.
Adapted from A. S. Donahue's Gemini-assisted iteration 123 draft (module 118).
-/

open Erdos142.M03_2D_AlmostPeriodMassTransfer

namespace Erdos142.M03_2D_Bogolyubov

theorem intFinSum_indicator (g : Nat → Int) (x0 : Nat) :
    ∀ M, x0 < M → intFinSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [intFinSum]; by_cases heq : M = x0
    · subst heq
      have hz : intFinSum (fun i => if i = M then g i else 0) M = 0 := by
        apply Eq.trans _ (intFinSum_zero M)
        apply intFinSum_congr
        intro i hi
        have : i ≠ M := by omega
        simp [this]
      rw [hz]; simp
    · simp [heq, intFinSum_indicator g x0 M (by omega)]

def f5Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => ((x % 5) * (y % 5) + f5Dot n (x / 5) (y / 5)) % 5

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub; rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]
theorem f5Sub_self (n x : Nat) : f5Sub n x x = 0 := f5Add_neg_self n x
theorem f5Dot_comm : ∀ n x y, f5Dot n x y = f5Dot n y x
  | 0, _, _ => rfl | n + 1, x, y => by unfold f5Dot; rw [Nat.mul_comm (x % 5) (y % 5), f5Dot_comm n (x / 5) (y / 5)]
theorem f5Dot_add_right : ∀ n g x y, f5Dot n g (f5Add n x y) = (f5Dot n g x + f5Dot n g y) % 5
  | 0, _, _, _ => rfl
  | n + 1, g, x, y => by
    unfold f5Dot f5Add
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Dot_add_right n (g / 5) (x / 5) (y / 5)]
    rw [Nat.add_mod, Nat.mul_mod (g % 5), Nat.mod_mod (x % 5 + y % 5), ← Nat.mul_mod, Nat.mod_mod (f5Dot n _ _ + _), ← Nat.add_mod]
    rw [Nat.add_mod ((g % 5 * (x % 5) + _) % 5), Nat.mod_mod, Nat.mod_mod (g % 5 * (y % 5) + _), ← Nat.add_mod]
    congr 1; grind
theorem f5Dot_add_left (n g1 g2 x : Nat) : f5Dot n (f5Add n g1 g2) x = (f5Dot n g1 x + f5Dot n g2 x) % 5 := by
  rw [f5Dot_comm, f5Dot_add_right, f5Dot_comm n x g1, f5Dot_comm n x g2]

theorem f5Dot_neg_left (n g x : Nat) : (f5Dot n (f5Neg n g) x + f5Dot n g x) % 5 = 0 := by
  rw [← f5Dot_add_left, f5Add_comm, f5Add_neg_self]
  have hz : ∀ m y, f5Dot m 0 y = 0 := by intro m; induction m with | zero => intro _; rfl | succ q ih => intro y; unfold f5Dot; simp [ih]
  rw [hz]
theorem f5Dot_zero_left : ∀ m y, f5Dot m 0 y = 0
  | 0, _ => rfl | q + 1, y => by unfold f5Dot; simp [f5Dot_zero_left q]

structure Cyc5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
def cZero : Cyc5 := ⟨0, 0, 0, 0, 0⟩
def cAdd (a b : Cyc5) : Cyc5 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩
def cScale (k : Int) (a : Cyc5) : Cyc5 := ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4⟩
def cConj (a : Cyc5) : Cyc5 := ⟨a.c0, a.c4, a.c3, a.c2, a.c1⟩
def cSigma2 (a : Cyc5) : Cyc5 := ⟨a.c0, a.c3, a.c1, a.c4, a.c2⟩
def cMul (a b : Cyc5) : Cyc5 :=
  ⟨a.c0*b.c0 + a.c1*b.c4 + a.c2*b.c3 + a.c3*b.c2 + a.c4*b.c1,
   a.c0*b.c1 + a.c1*b.c0 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2,
   a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0 + a.c3*b.c4 + a.c4*b.c3,
   a.c0*b.c3 + a.c1*b.c2 + a.c2*b.c1 + a.c3*b.c0 + a.c4*b.c4,
   a.c0*b.c4 + a.c1*b.c3 + a.c2*b.c2 + a.c3*b.c1 + a.c4*b.c0⟩
def cTrace (a : Cyc5) : Int := 4 * a.c0 - a.c1 - a.c2 - a.c3 - a.c4
def gnorm (a : Cyc5) : Int := cTrace (cMul a (cConj a))
def zetaPow (r : Nat) : Cyc5 :=
  match r % 5 with
  | 0 => ⟨1, 0, 0, 0, 0⟩ | 1 => ⟨0, 1, 0, 0, 0⟩ | 2 => ⟨0, 0, 1, 0, 0⟩ | 3 => ⟨0, 0, 0, 1, 0⟩ | _ => ⟨0, 0, 0, 0, 1⟩
def cycFinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => cZero | k + 1 => cAdd (cycFinSum f k) (f k)

theorem cAdd_zero_left (a : Cyc5) : cAdd cZero a = a := by cases a; simp [cAdd, cZero]
theorem cTrace_add (a b : Cyc5) : cTrace (cAdd a b) = cTrace a + cTrace b := by cases a; cases b; simp [cTrace, cAdd]; omega
theorem cTrace_zero : cTrace cZero = 0 := rfl
theorem cTrace_scale (k : Int) (a : Cyc5) : cTrace (cScale k a) = k * cTrace a := by cases a; simp [cTrace, cScale]; grind
theorem cConj_add (a b : Cyc5) : cConj (cAdd a b) = cAdd (cConj a) (cConj b) := by cases a; cases b; simp [cConj, cAdd]
theorem cConj_zero : cConj cZero = cZero := rfl
theorem cConj_scale (k : Int) (a : Cyc5) : cConj (cScale k a) = cScale k (cConj a) := by cases a; simp [cConj, cScale]
theorem cMul_add_left (a b c : Cyc5) : cMul a (cAdd b c) = cAdd (cMul a b) (cMul a c) := by cases a; cases b; cases c; simp [cMul, cAdd] <;> grind
theorem cMul_add_right (a b c : Cyc5) : cMul (cAdd a b) c = cAdd (cMul a c) (cMul b c) := by cases a; cases b; cases c; simp [cMul, cAdd] <;> grind
theorem cMul_zero_left (a : Cyc5) : cMul cZero a = cZero := by cases a; simp [cMul, cZero]
theorem cMul_zero_right (a : Cyc5) : cMul a cZero = cZero := by cases a; simp [cMul, cZero]
theorem cMul_comm (a b : Cyc5) : cMul a b = cMul b a := by cases a; cases b; simp [cMul] <;> grind
theorem cMul_assoc (a b c : Cyc5) : cMul (cMul a b) c = cMul a (cMul b c) := by cases a; cases b; cases c; simp [cMul] <;> grind
theorem cMul_scale_left (k : Int) (a b : Cyc5) : cMul (cScale k a) b = cScale k (cMul a b) := by cases a; cases b; simp [cMul, cScale] <;> grind
theorem cMul_scale_right (k : Int) (a b : Cyc5) : cMul a (cScale k b) = cScale k (cMul a b) := by cases a; cases b; simp [cMul, cScale] <;> grind

theorem gnorm_nonneg (a : Cyc5) : 0 <= gnorm a := by
  cases a with
  | mk a0 a1 a2 a3 a4 =>
    have hid : gnorm ⟨a0, a1, a2, a3, a4⟩ =
        (a0 - a1)*(a0 - a1) + (a0 - a2)*(a0 - a2) + (a0 - a3)*(a0 - a3) + (a0 - a4)*(a0 - a4) +
        (a1 - a2)*(a1 - a2) + (a1 - a3)*(a1 - a3) + (a1 - a4)*(a1 - a4) +
        (a2 - a3)*(a2 - a3) + (a2 - a4)*(a2 - a4) + (a3 - a4)*(a3 - a4) := by
      simp [gnorm, cTrace, cMul, cConj]; grind
    rw [hid]
    have := int_sq_nonneg (a0-a1); have := int_sq_nonneg (a0-a2); have := int_sq_nonneg (a0-a3); have := int_sq_nonneg (a0-a4)
    have := int_sq_nonneg (a1-a2); have := int_sq_nonneg (a1-a3); have := int_sq_nonneg (a1-a4); have := int_sq_nonneg (a2-a3); have := int_sq_nonneg (a2-a4); have := int_sq_nonneg (a3-a4); omega

theorem cyc5_gnorm_sq_lb (u : Cyc5) : 2 * gnorm (cMul u (cConj u)) <= gnorm u * gnorm u := by
  have hnn := gnorm_nonneg (cMul u (cSigma2 u))
  have hid : gnorm u * gnorm u - 2 * gnorm (cMul u (cConj u)) = 2 * gnorm (cMul u (cSigma2 u)) := by
    cases u; simp [gnorm, cTrace, cMul, cConj, cSigma2]; grind
  omega

/-- Trace after a phase shift of a self-conjugate square. -/

theorem cyc5_selfconj_bogolyubov_1line_lb (u : Cyc5) (r : Nat) :
    let v := cMul u (cConj u)
    2 * (gnorm v + cTrace (cMul (cMul v v) (zetaPow r))) = gnorm (cMul v (cAdd (zetaPow 0) (zetaPow r))) ∧
    - gnorm v <= cTrace (cMul (cMul v v) (zetaPow r)) := by
  intro v
  have hcv : cConj v = v := by unfold v; cases u; simp [cConj, cMul] <;> grind
  have general : ∀ w : Cyc5, cConj w = w →
      2 * (gnorm w + cTrace (cMul (cMul w w) (zetaPow r))) =
        gnorm (cMul w (cAdd (zetaPow 0) (zetaPow r))) := by
    intro w h
    cases w with
    | mk a b c d e =>
      have hb := congrArg Cyc5.c1 h
      have hc := congrArg Cyc5.c2 h
      change e = b at hb
      change d = c at hc
      subst e
      subst d
      unfold zetaPow
      have hr := Nat.mod_lt r (by omega : 0 < 5)
      match he : r % 5 with
      | 0 | 1 | 2 | 3 | 4 => simp [gnorm, cTrace, cMul, cConj, cAdd] <;> grind
      | _ + 5 => omega
  have hid := general v hcv

  have hnn := gnorm_nonneg (cMul v (cAdd (zetaPow 0) (zetaPow r)))
  exact ⟨hid, by omega⟩

theorem zetaPow_mul (a b : Nat) : cMul (zetaPow a) (zetaPow b) = zetaPow (a + b) := by
  unfold zetaPow; have ha := Nat.mod_lt a (by omega : 0 < 5); have hb := Nat.mod_lt b (by omega : 0 < 5); rw [Nat.add_mod a b 5]
  match ha' : a % 5, hb' : b % 5 with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => simp [cMul]
  | _ + 5, _ => omega | _, _ + 5 => omega
theorem cConj_zetaPow (a : Nat) : cConj (zetaPow a) = zetaPow (5 - a % 5) := by
  unfold zetaPow; have ha := Nat.mod_lt a (by omega : 0 < 5)
  match ha' : a % 5 with | 0 | 1 | 2 | 3 | 4 => simp [cConj] | _ + 5 => omega

theorem cycFinSum_congr {f g : Nat → Cyc5} : ∀ k, (∀ i, i < k → f i = g i) → cycFinSum f k = cycFinSum g k
  | 0, _ => rfl | k + 1, h => by simp only [cycFinSum]; rw [cycFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
theorem cycFinSum_add (f g : Nat → Cyc5) : ∀ k, cycFinSum (fun i => cAdd (f i) (g i)) k = cAdd (cycFinSum f k) (cycFinSum g k)
  | 0 => by simp [cycFinSum, cAdd_zero_left]
  | k + 1 => by simp only [cycFinSum]; rw [cycFinSum_add f g k]; cases cycFinSum f k; cases cycFinSum g k; cases f k; cases g k; simp [cAdd] <;> omega
theorem cycFinSum_swap (F : Nat → Nat → Cyc5) :
    ∀ m k, cycFinSum (fun i => cycFinSum (fun j => F i j) k) m = cycFinSum (fun j => cycFinSum (fun i => F i j) m) k
  | 0, k => by
    have hz : ∀ m, cycFinSum (fun _ => cZero) m = cZero := by
      intro m
      induction m with
      | zero => rfl
      | succ j ih => rw [cycFinSum, ih, cAdd_zero_left]
    simp only [cycFinSum, hz]
  | m + 1, k => by simp only [cycFinSum]; rw [cycFinSum_swap F m k, cycFinSum_add (fun j => cycFinSum (fun i => F i j) m) (fun j => F m j) k]
theorem cycFinSum_mul_left (c : Cyc5) (f : Nat → Cyc5) : ∀ k, cycFinSum (fun i => cMul c (f i)) k = cMul c (cycFinSum f k)
  | 0 => by simp [cycFinSum, cMul_zero_right] | k + 1 => by simp only [cycFinSum]; rw [cycFinSum_mul_left c f k, cMul_add_left]
theorem cycFinSum_mul_right (c : Cyc5) (f : Nat → Cyc5) : ∀ k, cycFinSum (fun i => cMul (f i) c) k = cMul (cycFinSum f k) c
  | 0 => by simp [cycFinSum, cMul_zero_left] | k + 1 => by simp only [cycFinSum]; rw [cycFinSum_mul_right c f k, cMul_add_right]
theorem cycFinSum_conj (f : Nat → Cyc5) : ∀ k, cConj (cycFinSum f k) = cycFinSum (fun i => cConj (f i)) k
  | 0 => by simp [cycFinSum, cConj_zero] | k + 1 => by simp only [cycFinSum]; rw [cConj_add, cycFinSum_conj f k]
theorem cycFinSum_trace (f : Nat → Cyc5) : ∀ k, cTrace (cycFinSum f k) = intFinSum (fun i => cTrace (f i)) k
  | 0 => by simp [cycFinSum, intFinSum, cTrace_zero] | k + 1 => by simp only [cycFinSum, intFinSum]; rw [cTrace_add, cycFinSum_trace f k]
theorem cycFinSum_base5_split (f : Nat → Cyc5) :
    ∀ m, cycFinSum f (5 * m) = cycFinSum (fun r => cycFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [cycFinSum, cAdd_zero_left]
  | m + 1 => by
    have hs : ∀ k, cycFinSum f (5 * m + k) = cAdd (cycFinSum f (5 * m)) (cycFinSum (fun r => f (r + 5 * m)) k) := by
      intro k; induction k with
      | zero => cases cycFinSum f (5 * m); simp [cycFinSum, cAdd, cZero]
      | succ r ihr =>
        rw [← Nat.add_assoc, cycFinSum, cycFinSum, ihr, Nat.add_comm r (5 * m)]
        simp [cAdd] <;> omega
    rw [Nat.mul_succ, hs 5, cycFinSum_base5_split f m, ← cycFinSum_add]
    apply cycFinSum_congr 5; intro r _; simp [cycFinSum]

theorem f5_char_orthog_trace (u : Cyc5) :
    ∀ n a, a < 5 ^ n → cTrace (cMul u (cycFinSum (fun x => zetaPow (f5Dot n a x)) (5 ^ n))) =
           if a = 0 then ((5 ^ n : Nat) : Int) * cTrace u else 0
  | 0, a, ha => by simp at ha; subst ha; simp [cycFinSum, f5Dot, zetaPow, cAdd_zero_left]; cases u; simp [cMul, cTrace]
  | n + 1, a, ha => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, cycFinSum_base5_split]
    have hfact : ∀ r, r < 5 → cycFinSum (fun q => zetaPow (f5Dot (n + 1) a (r + 5 * q))) (5 ^ n) =
        cMul (zetaPow ((a % 5) * r)) (cycFinSum (fun q => zetaPow (f5Dot n (a / 5) q)) (5 ^ n)) := by
      intro r hr; rw [← cycFinSum_mul_left]; apply cycFinSum_congr (5 ^ n); intro q _
      rw [f5Dot]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add, zetaPow_mul]
      unfold zetaPow; rw [Nat.mod_mod]
    rw [cycFinSum_congr 5 hfact, cycFinSum_mul_right, ← cMul_assoc]
    have ha_div : a / 5 < 5 ^ n := by rw [Nat.pow_succ] at ha; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr ha
    have ih := f5_char_orthog_trace (cMul u (cycFinSum (fun r => zetaPow ((a % 5) * r)) 5)) n (a / 5) ha_div
    rw [ih]
    have h1d : ∀ d : Fin 5, cTrace (cMul u (cycFinSum (fun r => zetaPow (d.val * r)) 5)) = if d.val = 0 then 5 * cTrace u else 0 := by
      intro d; match d with
      | ⟨0, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace] <;> omega
      | ⟨1, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace] <;> omega
      | ⟨2, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace] <;> omega
      | ⟨3, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace] <;> omega
      | ⟨4, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace] <;> omega
    have h1d' := h1d ⟨a % 5, Nat.mod_lt a (by omega)⟩
    have hdiv_mod := Nat.div_add_mod a 5
    by_cases ha0 : a = 0
    · subst ha0; simp only [Nat.zero_div, Nat.zero_mod, ite_true] at h1d' ⊢; rw [h1d']; push_cast; grind
    · simp only [ha0, ite_false]
      by_cases hd0 : a / 5 = 0
      · have hm_nz : a % 5 ≠ 0 := by omega
        simp only [hd0, ite_true]; simp only [hm_nz, ite_false] at h1d'; rw [h1d']; simp
      · simp [hd0]

/-! ### Fourier sums and the spectrum -/

def ind2D (A : Nat → Nat → Bool) (h g : Nat) : Int := if A h g then 1 else 0
def card2D (n : Nat) (A : Nat → Nat → Bool) : Int :=
  intFinSum (fun h => intFinSum (fun g => ind2D A h g) (5 ^ n)) (5 ^ n)
def dft2D (n : Nat) (A : Nat → Nat → Bool) (a b : Nat) : Cyc5 :=
  cycFinSum (fun h => cycFinSum (fun g => cScale (ind2D A h g) (zetaPow (f5Dot n a h + f5Dot n b g))) (5 ^ n)) (5 ^ n)
def spec2D (n : Nat) (A : Nat → Nat → Bool) (η : Int) (a b : Nat) : Bool :=
  decide (η < gnorm (dft2D n A a b))
def r4_2D (n : Nat) (A : Nat → Nat → Bool) (x y : Nat) : Int :=
  intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun h2 => intFinSum (fun g2 =>
    intFinSum (fun h3 => intFinSum (fun g3 =>
      ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 *
      ind2D A (f5Sub n (f5Add n h1 h2) (f5Add n h3 x)) (f5Sub n (f5Add n g1 g2) (f5Add n g3 y)))
      (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)

/-! ### Expanding a single Fourier factor -/

def phase (n a b x y : Nat) := zetaPow (f5Dot n a x + f5Dot n b y)

def total (n : Nat) (F : Nat → Nat → Cyc5) : Int :=
  intFinSum (fun a => intFinSum (fun b => cTrace (F a b)) (5^n)) (5^n)

def moment (n : Nat) (A : Nat → Nat → Bool) (f : Nat → Nat → Int) : Int :=
  intFinSum (fun h => intFinSum (fun g => ind2D A h g * f h g) (5^n)) (5^n)

private theorem moment_congr (n : Nat) (A : Nat → Nat → Bool)
    {f g : Nat → Nat → Int} (h : ∀ x y, x < 5 ^ n → y < 5^n → f x y = g x y) :
    moment n A f = moment n A g := by
  unfold moment
  apply intFinSum_congr
  intro x hx
  apply intFinSum_congr
  intro y hy
  rw [h x y hx hy]

private theorem total_expand (n : Nat) (A : Nat → Nat → Bool)
    (W : Nat → Nat → Nat → Nat → Cyc5) (F : Nat → Nat → Cyc5) :
    total n (fun a b => cMul
      (cycFinSum (fun h => cycFinSum (fun g => cScale (ind2D A h g) (W a b h g)) (5^n)) (5^n))
      (F a b)) =
    moment n A (fun h g => total n (fun a b => cMul (W a b h g) (F a b))) := by
  unfold total moment
  simp only [← cycFinSum_mul_right, cycFinSum_trace, cMul_scale_left, cTrace_scale]
  have hsw : ∀ (g : Nat → Nat → Nat → Int),
      intFinSum (fun b => intFinSum (fun h => intFinSum (fun k => g b h k) (5^n)) (5^n)) (5^n) =
      intFinSum (fun h => intFinSum (fun k => intFinSum (fun b => g b h k) (5^n)) (5^n)) (5^n) := by
    intro g
    rw [intFinSum_swap]
    apply intFinSum_congr
    intro h _
    rw [intFinSum_swap]
  rw [intFinSum_congr (5^n) (fun _ _ => hsw _), intFinSum_swap]
  apply intFinSum_congr
  intro h _
  rw [intFinSum_swap]
  apply intFinSum_congr
  intro k _
  simp only [intFinSum_mul_left]

private theorem expand_pos (n : Nat) (A : Nat → Nat → Bool) (F : Nat → Nat → Cyc5) :
    total n (fun a b => cMul (dft2D n A a b) (F a b)) =
      moment n A (fun h g => total n (fun a b => cMul (phase n a b h g) (F a b))) :=
  total_expand n A (phase n) F

private theorem expand_neg (n : Nat) (A : Nat → Nat → Bool) (F : Nat → Nat → Cyc5) :
    total n (fun a b => cMul (cConj (dft2D n A a b)) (F a b)) =
      moment n A (fun h g => total n (fun a b => cMul (cConj (phase n a b h g)) (F a b))) := by
  simp only [dft2D, cycFinSum_conj, cConj_scale]
  exact total_expand n A (fun a b h g => cConj (phase n a b h g)) F

private theorem phase_add (n a b h g x y : Nat) :
    cMul (phase n a b h g) (phase n a b x y) =
      phase n a b (f5Add n h x) (f5Add n g y) := by
  unfold phase
  rw [zetaPow_mul, f5Dot_add_right, f5Dot_add_right]
  unfold zetaPow
  rw [show (f5Dot n a h + f5Dot n b g + (f5Dot n a x + f5Dot n b y)) % 5 =
     ((f5Dot n a h + f5Dot n a x) % 5 + (f5Dot n b g + f5Dot n b y) % 5) % 5 by omega]

private theorem phase_neg (n a b h g : Nat) :
    cConj (phase n a b h g) = phase n a b (f5Neg n h) (f5Neg n g) := by
  unfold phase
  rw [cConj_zetaPow, f5Dot_comm n a h, f5Dot_comm n b g,
      f5Dot_comm n a (f5Neg n h), f5Dot_comm n b (f5Neg n g)]
  have hx := f5Dot_neg_left n h a
  have hy := f5Dot_neg_left n g b
  unfold zetaPow
  rw [show (5 - (f5Dot n h a + f5Dot n g b) % 5) % 5 =
     (f5Dot n (f5Neg n h) a + f5Dot n (f5Neg n g) b) % 5 by omega]

private theorem phase_sub (n a b h g x y : Nat) :
    cMul (phase n a b h g) (cConj (phase n a b x y)) =
    phase n a b (f5Sub n h x) (f5Sub n g y) := by
  rw [phase_neg, phase_add]
  rfl

def volume (n : Nat) : Int := ((5^n : Nat) : Int) * ((5^n : Nat) : Int)

private theorem sum_phase (n h g : Nat) (hh : h < 5^n) (hg : g < 5^n) :
    total n (fun a b => phase n a b h g) =
    if h = 0 ∧ g = 0 then 4 * volume n else 0 := by
  have aux : ∀ u : Cyc5, intFinSum (fun b => cTrace (cMul u (zetaPow (f5Dot n b g)))) (5^n) =
      if g = 0 then ((5^n : Nat) : Int) * cTrace u else 0 := by
    intro u
    have he := f5_char_orthog_trace u n g hg
    rw [← cycFinSum_mul_left, cycFinSum_trace] at he
    rw [← he]
    apply intFinSum_congr
    intro b _
    rw [f5Dot_comm]
  have aux2 := f5_char_orthog_trace (zetaPow 0) n h hh
  have one : ∀ u : Cyc5, cMul (zetaPow 0) u = u := by
    intro u; cases u; simp [cMul, zetaPow]
  rw [one, cycFinSum_trace] at aux2
  unfold total phase
  simp only [← zetaPow_mul, aux]
  by_cases eg : g = 0
  · simp only [eg, ite_true, and_true, intFinSum_mul_left]
    have hc := intFinSum_congr (5^n) (fun a _ =>
      congrArg (fun r => cTrace (zetaPow r)) (f5Dot_comm n a h))
    rw [hc, aux2]
    have ht : cTrace (zetaPow 0) = 4 := rfl
    rw [ht]
    unfold volume
    split <;> grind
  · simp [eg, intFinSum_zero]

private theorem delta_phase (n x y h g : Nat) (hx : x < 5^n) (hy : y < 5^n)
    (hh : h < 5^n) (hg : g < 5^n) :
    total n (fun a b => cMul (cConj (phase n a b h g)) (phase n a b x y)) =
      if h = x ∧ g = y then 4 * volume n else 0 := by
  have aux : ∀ u v, u < 5 ^ n → v < 5 ^ n → (f5Sub n u v = 0 ↔ v = u) := by
    intro u v hu hv
    constructor
    · intro he
      have hsub := f5Sub_add_cancel n u v hu
      rw [he, f5Add_comm, f5Add_zero_right n v hv] at hsub
      exact hsub
    · intro he
      rw [he, f5Sub_self]
  have hc : ∀ a b, cMul (cConj (phase n a b h g)) (phase n a b x y) =
      phase n a b (f5Sub n x h) (f5Sub n y g) := by
    intro a b; rw [cMul_comm, phase_sub]
  simp only [hc]
  rw [sum_phase n (f5Sub n x h) (f5Sub n y g) (f5Add_lt n _ _) (f5Add_lt n _ _)]
  simp only [aux x h hx hh, aux y g hy hg]

private theorem inverse (n : Nat) (A : Nat → Nat → Bool)
    (x y : Nat) (hx : x < 5^n) (hy : y < 5^n) :
    total n (fun a b => cMul (cConj (dft2D n A a b)) (phase n a b x y)) =
        4 * volume n * ind2D A x y := by
  rw [expand_neg n A (fun a b => phase n a b x y)]
  have hsingle : ∀ h, h < 5^n →
      intFinSum (fun g => ind2D A h g *
        total n (fun a b => cMul (cConj (phase n a b h g)) (phase n a b x y))) (5^n) =
      if h = x then 4 * volume n * ind2D A h y else 0 := by
    intro h hh
    by_cases he : h = x
    · simp only [he, ite_true]
      rw [← intFinSum_indicator (fun g => 4 * volume n * ind2D A x g) y (5^n) hy]
      apply intFinSum_congr
      intro g hg
      rw [delta_phase n x y x g hx hy hx hg]
      by_cases hg' : g = y <;> simp [hg', Int.mul_comm]
    · simp only [he, ite_false]
      apply Eq.trans _ (intFinSum_zero (5^n))
      apply intFinSum_congr
      intro g hg
      rw [delta_phase n x y h g hx hy hh hg]
      simp [he]
  unfold moment
  rw [intFinSum_congr _ hsingle, intFinSum_indicator (fun h => 4 * volume n * ind2D A h y) x _ hx]

/-- Parseval for the trace norm, with its threshold counting consequence. -/

theorem f5_2d_parseval_and_large_spectrum (n : Nat) (A : Nat → Nat → Bool) (η : Int) (_hη_nn : 0 <= η) :
    let N2 : Int := ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)
    intFinSum (fun a => intFinSum (fun b => gnorm (dft2D n A a b)) (5 ^ n)) (5 ^ n) = 4 * N2 * card2D n A ∧
    card2D n (spec2D n A η) * η <= 4 * N2 * card2D n A := by
  intro N2
  -- Counting above a threshold also works for negative thresholds.

  have hp : total n (fun a b => cMul (dft2D n A a b) (cConj (dft2D n A a b))) =
      4 * N2 * card2D n A := by
    rw [expand_pos n A (fun a b => cConj (dft2D n A a b))]
    unfold card2D moment
    rw [← intFinSum_mul_left]
    apply intFinSum_congr
    intro x hx
    rw [← intFinSum_mul_left]
    apply intFinSum_congr
    intro y hy
    have he : ∀ a b, cMul (phase n a b x y) (cConj (dft2D n A a b)) =
        cMul (cConj (dft2D n A a b)) (phase n a b x y) := fun _ _ => cMul_comm _ _
    simp only [he]
    rw [inverse n A x y hx hy]
    unfold ind2D
    cases A x y <;> simp [N2, volume]
  refine ⟨hp, ?_⟩
  rw [← hp]
  unfold card2D total
  rw [← intFinSum_mul_right]
  apply intFinSum_mono
  intro a _
  rw [← intFinSum_mul_right]
  apply intFinSum_mono
  intro b _
  change ind2D (spec2D n A η) a b * η ≤ gnorm (dft2D n A a b)
  have h := gnorm_nonneg (dft2D n A a b)
  unfold ind2D spec2D
  by_cases he : η < gnorm (dft2D n A a b)
  · simpa [he] using Int.le_of_lt he
  · simpa [he] using h

private theorem swap_mul (a b c : Cyc5) : cMul a (cMul b c) = cMul b (cMul a c) := by
  rw [← cMul_assoc, cMul_comm a b, cMul_assoc]

private theorem conj_mul (a b : Cyc5) : cMul (cConj a) (cConj b) = cConj (cMul a b) := by
  cases a; cases b; simp [cConj, cMul] <;> grind

private theorem third_step (n : Nat) (A : Nat → Nat → Bool) (h g x y : Nat) :
    total n (fun a b =>
      let u := cConj (dft2D n A a b)
      cMul (phase n a b h g) (cMul u (cMul u (cConj (phase n a b x y))))) =
    moment n A (fun r s => 4 * volume n *
      ind2D A (f5Sub n h (f5Add n r x)) (f5Sub n g (f5Add n s y))) := by
  have hs : ∀ a b, cMul (phase n a b h g) (cMul (cConj (dft2D n A a b))
      (cMul (cConj (dft2D n A a b)) (cConj (phase n a b x y)))) =
    cMul (cConj (dft2D n A a b)) (cMul (phase n a b h g)
      (cMul (cConj (dft2D n A a b)) (cConj (phase n a b x y)))) := fun _ _ => swap_mul _ _ _
  simp only [hs]
  rw [expand_neg n A (fun a b => cMul (phase n a b h g)
      (cMul (cConj (dft2D n A a b)) (cConj (phase n a b x y))))]
  apply moment_congr
  intro r s _ _
  have he : ∀ a b, cMul (cConj (phase n a b r s)) (cMul (phase n a b h g)
      (cMul (cConj (dft2D n A a b)) (cConj (phase n a b x y)))) =
    cMul (cConj (dft2D n A a b))
      (phase n a b (f5Sub n h (f5Add n r x)) (f5Sub n g (f5Add n s y))) := by
    intro a b
    rw [swap_mul, swap_mul (cConj (phase n a b r s)), swap_mul (phase n a b h g),
      conj_mul, phase_add, phase_sub]
  simp only [he]
  exact inverse n A _ _ (f5Add_lt n _ _) (f5Add_lt n _ _)

private theorem second_step (n : Nat) (A : Nat → Nat → Bool) (h g x y : Nat) :
    total n (fun a b =>
      let u := dft2D n A a b
      cMul (phase n a b h g) (cMul u (cMul (cConj u) (cMul (cConj u) (cConj (phase n a b x y)))))) =
    moment n A (fun h' g' => moment n A (fun r s => 4 * volume n *
      ind2D A (f5Sub n (f5Add n h h') (f5Add n r x)) (f5Sub n (f5Add n g g') (f5Add n s y)))) := by
  let f := fun a b => cMul (cConj (dft2D n A a b))
    (cMul (cConj (dft2D n A a b)) (cConj (phase n a b x y)))
  have hs : ∀ a b, cMul (phase n a b h g) (cMul (dft2D n A a b) (f a b)) =
    cMul (dft2D n A a b) (cMul (phase n a b h g) (f a b)) := fun _ _ => swap_mul _ _ _
  change total n (fun a b => cMul (phase n a b h g) (cMul (dft2D n A a b) (f a b))) = _
  simp only [hs]
  rw [expand_pos n A (fun a b => cMul (phase n a b h g) (f a b))]
  apply moment_congr
  intro h' g' _ _
  have he : ∀ a b, cMul (phase n a b h' g') (cMul (phase n a b h g) (f a b)) =
    cMul (phase n a b (f5Add n h h') (f5Add n g g')) (f a b) := by
    intro a b; rw [swap_mul, ← cMul_assoc, phase_add]
  simp only [he]
  exact third_step n A _ _ x y

/-- The trace integral of a fourth power counts fourfold representations. -/
theorem f5_2d_fourfold_sumdiff_fourier_identity (n : Nat) (A : Nat → Nat → Bool) (x y : Nat)
    (_hx : x < 5 ^ n) (_hy : y < 5 ^ n) :
    let N2 : Int := ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)
    4 * N2 * r4_2D n A x y =
    intFinSum (fun a => intFinSum (fun b =>
      let v := cMul (dft2D n A a b) (cConj (dft2D n A a b))
      cTrace (cMul (cMul v v) (cConj (zetaPow (f5Dot n a x + f5Dot n b y))))) (5 ^ n)) (5 ^ n) := by
  intro N2
  -- The phase uses only the first n digits.

  let F := fun a b =>
    let u := dft2D n A a b
    cMul u (cMul (cConj u) (cMul (cConj u) (cConj (phase n a b x y))))
  have he : ∀ u c : Cyc5, cMul (cMul (cMul u (cConj u)) (cMul u (cConj u))) c =
    cMul u (cMul u (cMul (cConj u) (cMul (cConj u) c))) := by
    intro u c
    rw [cMul_assoc, cMul_assoc, cMul_assoc, swap_mul (cConj u)]
  simp only [he]
  change _ = total n (fun a b => cMul (dft2D n A a b) (F a b))
  rw [expand_pos n A F]
  have hh : ∀ h g, total n (fun a b => cMul (phase n a b h g) (F a b)) =
      moment n A (fun h' g' => moment n A (fun r s => 4 * volume n *
        ind2D A (f5Sub n (f5Add n h h') (f5Add n r x)) (f5Sub n (f5Add n g g') (f5Add n s y)))) :=
    fun h g => second_step n A h g x y
  simp only [hh]
  unfold r4_2D moment
  simp only [← intFinSum_mul_left]
  apply intFinSum_congr
  intro h _
  apply intFinSum_congr
  intro g _
  apply intFinSum_congr
  intro h' _
  apply intFinSum_congr
  intro g' _
  apply intFinSum_congr
  intro r _
  apply intFinSum_congr
  intro s _
  change 4 * volume n * _ = _
  ac_rfl

/-- Lower bound for a point annihilating the large spectrum. -/

theorem m03_2d_bogolyubov_subspace_inclusion (n : Nat) (A : Nat → Nat → Bool) (η : Int) (hη_nn : 0 <= η)
    (x y : Nat) (hx : x < 5 ^ n) (hy : y < 5 ^ n)
    (hann : ∀ a b, a < 5 ^ n → b < 5 ^ n → spec2D n A η a b = true → (f5Dot n a x + f5Dot n b y) % 5 = 0) :
    let N2 : Int := ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)
    let C := card2D n A
    2 * ((C * C) * (C * C)) - η * N2 * C <= 2 * N2 * r4_2D n A x y := by
  intro N2 C
  have h4 := f5_2d_fourfold_sumdiff_fourier_identity n A x y hx hy
  have hp := (f5_2d_parseval_and_large_spectrum n A η hη_nn).1

  have h00_val : let v0 := cMul (dft2D n A 0 0) (cConj (dft2D n A 0 0))
      cTrace (cMul (cMul v0 v0) (cConj (zetaPow (f5Dot n 0 x + f5Dot n 0 y)))) = 4 * ((C * C) * (C * C)) := by
    have hd0 : dft2D n A 0 0 = cScale C (zetaPow 0) := by
      unfold dft2D C card2D
      have hsc_sum : ∀ (f : Nat → Int) k, cycFinSum (fun i => cScale (f i) (zetaPow 0)) k = cScale (intFinSum f k) (zetaPow 0) := by
        intro f k; induction k with
        | zero => simp [cycFinSum, intFinSum, cScale, cZero]
        | succ r ih => simp only [cycFinSum, intFinSum]; rw [ih]; simp [cAdd, cScale, zetaPow] <;> grind
      rw [cycFinSum_congr (5 ^ n) (fun h _ => by
        rw [cycFinSum_congr (5 ^ n) (fun g _ => by rw [f5Dot_zero_left, f5Dot_zero_left]), hsc_sum]), hsc_sum]
    rw [hd0, f5Dot_zero_left, f5Dot_zero_left]
    simp [cScale, cConj, cMul, cTrace, zetaPow] <;> grind
  have hpt_lb : ∀ a b, a < 5 ^ n → b < 5 ^ n →
      (if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) - η * gnorm (dft2D n A a b) <=
      2 * cTrace (cMul (cMul (cMul (dft2D n A a b) (cConj (dft2D n A a b))) (cMul (dft2D n A a b) (cConj (dft2D n A a b))))
                       (cConj (zetaPow (f5Dot n a x + f5Dot n b y)))) := by
    intro a b ha hb
    by_cases h00 : a = 0 ∧ b = 0
    · rw [h00.1, h00.2]; simp only [and_self, ite_true]
      rw [h00_val]; have := Int.mul_nonneg hη_nn (gnorm_nonneg (dft2D n A 0 0)); omega
    · simp only [h00, ite_false, Int.zero_sub]
      let u := dft2D n A a b; let v := cMul u (cConj u)
      change -(η * gnorm u) ≤ 2 * cTrace (cMul (cMul v v)
        (cConj (zetaPow (f5Dot n a x + f5Dot n b y))))
      by_cases hsp : spec2D n A η a b = true
      · have hz0 := hann a b ha hb hsp
        have hcz : cConj (zetaPow (f5Dot n a x + f5Dot n b y)) = zetaPow 0 := by
          rw [cConj_zetaPow]; unfold zetaPow; rw [hz0]
        rw [hcz]
        have hv2 : cTrace (cMul (cMul v v) (zetaPow 0)) = gnorm v := by
          have hcv : cConj v = v := by unfold v; cases u; simp [cConj, cMul] <;> grind
          have hmul1 : cMul (cMul v v) (zetaPow 0) = cMul v (cConj v) := by rw [hcv]; cases cMul v v; simp [zetaPow, cMul]
          unfold gnorm; rw [hmul1]
        rw [hv2]; have h1 := gnorm_nonneg v; have h2 := Int.mul_nonneg hη_nn (gnorm_nonneg u); omega
      · have hle_η : gnorm u <= η := by unfold u; unfold spec2D at hsp; simp only [decide_eq_true_eq] at hsp; omega
        have h1line := (cyc5_selfconj_bogolyubov_1line_lb u (5 - (f5Dot n a x + f5Dot n b y) % 5)).2
        rw [← cConj_zetaPow] at h1line
        have hsand := cyc5_gnorm_sq_lb u
        have hprod := Int.mul_le_mul_of_nonneg_right hle_η (gnorm_nonneg u)
        unfold v; omega
  have hsum := intFinSum_mono (5 ^ n) (fun a ha => intFinSum_mono (5 ^ n) (fun b hb => hpt_lb a b ha hb))
  have hL_eval : intFinSum (fun a => intFinSum (fun b =>
        (if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) - η * gnorm (dft2D n A a b)) (5 ^ n)) (5 ^ n) =
      8 * ((C * C) * (C * C)) - 4 * η * N2 * C := by
    have hsplit : intFinSum (fun a => intFinSum (fun b =>
          (if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) + (-(η * gnorm (dft2D n A a b)))) (5 ^ n)) (5 ^ n) =
        intFinSum (fun a => intFinSum (fun b => if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) (5 ^ n)) (5 ^ n) +
        (-η) * intFinSum (fun a => intFinSum (fun b => gnorm (dft2D n A a b)) (5 ^ n)) (5 ^ n) := by
      rw [intFinSum_congr (5 ^ n) (fun a _ => intFinSum_add _ _ (5 ^ n)), intFinSum_add]; congr 1
      rw [intFinSum_congr (5 ^ n) (fun a _ => by
        rw [intFinSum_congr (5 ^ n) (fun b _ => by grind : ∀ b, b < 5 ^ n → -(η * gnorm (dft2D n A a b)) = (-η) * gnorm (dft2D n A a b)),
            intFinSum_mul_left]), intFinSum_mul_left]
    have h00_sum : intFinSum (fun a => intFinSum (fun b => if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) (5 ^ n)) (5 ^ n) =
                   8 * ((C * C) * (C * C)) := by
      have c1 : ∀ a, intFinSum (fun b => if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) (5 ^ n) =
          if a = 0 then 8 * ((C * C) * (C * C)) else 0 := by
        intro a; by_cases ha : a = 0
        · subst ha
          simp only [true_and, ite_true]
          exact intFinSum_indicator (fun _ => 8 * ((C * C) * (C * C))) 0 _ (Nat.pow_pos (by omega))
        · simp [ha, intFinSum_zero]
      rw [intFinSum_congr (5 ^ n) (fun a _ => c1 a)]
      exact intFinSum_indicator (fun _ => 8 * ((C * C) * (C * C))) 0 _ (Nat.pow_pos (by omega))

    have hsub_re : ∀ a b, (if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) - η * gnorm (dft2D n A a b) =
        (if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) + (-(η * gnorm (dft2D n A a b))) := fun _ _ => by omega
    rw [intFinSum_congr (5 ^ n) (fun a _ => intFinSum_congr (5 ^ n) (fun b _ => hsub_re a b)), hsplit, h00_sum, hp]; grind
  change 4 * N2 * r4_2D n A x y = _ at h4
  rw [hL_eval, intFinSum_congr (5 ^ n) (fun a _ => intFinSum_mul_left 2 _ (5 ^ n)), intFinSum_mul_left, ← h4] at hsum
  have he : 2 * (4 * N2 * r4_2D n A x y) = 4 * (2 * N2 * r4_2D n A x y) := by grind
  have he' : 4 * η * N2 * C = 4 * (η * N2 * C) := by grind
  rw [he, he'] at hsum
  omega

/-- Transposition preserves the Fourier transform and its threshold sets. -/

theorem m03_2d_transpose_symmetric_annihilator (n : Nat) (A : Nat → Nat → Bool) (η : Int)
    (hsym : ∀ h g, h < 5 ^ n → g < 5 ^ n → A h g = A g h) (a b : Nat) :
    dft2D n A a b = dft2D n A b a ∧ spec2D n A η a b = spec2D n A η b a := by
  have hd : dft2D n A a b = dft2D n A b a := by
    unfold dft2D; rw [cycFinSum_swap]
    apply cycFinSum_congr (5 ^ n); intro g hg; apply cycFinSum_congr (5 ^ n); intro h hh
    unfold ind2D; rw [hsym h g hh hg, Nat.add_comm (f5Dot n a h) (f5Dot n b g)]
  exact ⟨hd, by unfold spec2D; rw [hd]⟩
/-! ### From a positive count to the covering hypothesis of Transfer -/

def annihilator (n : Nat) (A : Nat → Nat → Bool) (η : Int) (x y : Nat) : Bool :=
  (List.range (5^n)).all (fun a => (List.range (5^n)).all (fun b =>
    decide (spec2D n A η a b = true → (f5Dot n a x + f5Dot n b y) % 5 = 0)))

theorem annihilator_mem (n : Nat) (A : Nat → Nat → Bool) (η : Int) (x y : Nat) :
    annihilator n A η x y = true ↔
    ∀ a b, a < 5^n → b < 5^n → spec2D n A η a b = true →
      (f5Dot n a x + f5Dot n b y) % 5 = 0 := by
  simp only [annihilator, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

theorem annihilator_subgroup (n : Nat) (A : Nat → Nat → Bool) (η : Int) :
    Subgroup2D n (annihilator n A η) := by
  constructor
  · apply (annihilator_mem _ _ _ _ _).mpr
    intro a b _ _ _
    rw [f5Dot_comm n a 0, f5Dot_comm n b 0, f5Dot_zero_left, f5Dot_zero_left]
  · intro x y h g _ _ _ _ hx hg
    apply (annihilator_mem _ _ _ _ _).mpr
    intro a b ha hb hs
    have h1 := (annihilator_mem _ _ _ _ _).mp hx a b ha hb hs
    have h2 := (annihilator_mem _ _ _ _ _).mp hg a b ha hb hs
    rw [f5Dot_add_right, f5Dot_add_right]
    omega
  · intro x y _ _ hx
    apply (annihilator_mem _ _ _ _ _).mpr
    intro a b ha hb hs
    have h1 := (annihilator_mem _ _ _ _ _).mp hx a b ha hb hs
    rw [f5Dot_comm n a x, f5Dot_comm n b y] at h1
    rw [f5Dot_comm n a _, f5Dot_comm n b _]
    have h2 := f5Dot_neg_left n x a
    have h3 := f5Dot_neg_left n y b
    omega

private theorem positive_entry (f : Nat → Int) (N : Nat) (h : 0 < intFinSum f N) :
    ∃ i, i < N ∧ 0 < f i := by
  by_cases he : ∃ i, i < N ∧ 0 < f i
  · exact he
  have hle : ∀ i, i < N → f i ≤ 0 := by
    intro i hi
    by_cases hp : 0 < f i
    · exact False.elim (he ⟨i, hi, hp⟩)
    omega
  have hm := intFinSum_mono N hle
  rw [intFinSum_zero] at hm
  omega

private theorem fourfold_pos (n : Nat) (A : Nat → Nat → Bool) (x y : Nat)
    (hx : x < 5^n) (hy : y < 5^n) (hp : 0 < r4_2D n A x y) : fourfold n A x y := by
  unfold r4_2D at hp
  obtain ⟨a, ha, h⟩ := positive_entry _ _ hp
  obtain ⟨b, hb, h⟩ := positive_entry _ _ h
  obtain ⟨c, hc, h⟩ := positive_entry _ _ h
  obtain ⟨d, hd, h⟩ := positive_entry _ _ h
  obtain ⟨e, he, h⟩ := positive_entry _ _ h
  obtain ⟨f, hf, h⟩ := positive_entry _ _ h
  let i := f5Sub n (f5Add n a c) (f5Add n e x)
  let j := f5Sub n (f5Add n b d) (f5Add n f y)
  change 0 < ind2D A a b * ind2D A c d * ind2D A e f * ind2D A i j at h
  have h1 : A a b = true := by
    by_cases hm : A a b = true
    · exact hm
    simp [ind2D, hm] at h
  have h2 : A c d = true := by
    by_cases hm : A c d = true
    · exact hm
    simp [ind2D, hm] at h
  have h3 : A e f = true := by
    by_cases hm : A e f = true
    · exact hm
    simp [ind2D, hm] at h
  have h4 : A i j = true := by
    by_cases hm : A i j = true
    · exact hm
    simp [ind2D, hm] at h
  have recov : ∀ u v t, u < 5^n → t < 5^n →
      t = f5Add n u (f5Add n (f5Neg n v) (f5Neg n (f5Sub n u (f5Add n v t)))) := by
    intro u v t hu ht
    let w := f5Sub n u (f5Add n v t)
    have hr : f5Add n w (f5Add n v t) = u := f5Sub_add_cancel n u _ hu
    have heq : f5Add n (f5Add n w (f5Add n v t)) (f5Add n (f5Neg n v) (f5Neg n w)) = t := by
      rw [f5Add_comm n v t, f5Add_assoc, ← f5Add_assoc n (f5Add n t v),
          f5Add_assoc n t v, f5Add_neg_self, f5Add_zero_right n t ht,
          ← f5Add_assoc, f5Add_comm n w t, f5Add_assoc, f5Add_neg_self, f5Add_zero_right n t ht]
    rw [hr] at heq
    exact heq.symm
  exact ⟨a,b,c,d,e,f,i,j,ha,hb,hc,hd,he,hf,f5Add_lt n _ _,f5Add_lt n _ _,
         h1,h2,h3,h4,recov _ _ _ (f5Add_lt n _ _) hx,recov _ _ _ (f5Add_lt n _ _) hy⟩

/-- The strict threshold gives an actual four-term representation of each
annihilator point. No codimension estimate is assumed or asserted. -/
theorem annihilator_fourfold (n : Nat) (A : Nat → Nat → Bool) (η : Int)
    (hη : 0 ≤ η) (hC : 0 < card2D n A)
    (hcut : η * volume n < 2 * (card2D n A * card2D n A) * card2D n A)
    (x y : Nat) (hx : x < 5^n) (hy : y < 5^n) (hm : annihilator n A η x y = true) :
    fourfold n A x y := by
  have hh := m03_2d_bogolyubov_subspace_inclusion n A η hη x y hx hy
    ((annihilator_mem _ _ _ _ _).mp hm)
  have hlt := Int.mul_lt_mul_of_pos_right hcut hC
  let C := card2D n A
  have he : 2 * (C * C) * C * C = 2 * (C*C*(C*C)) := by ac_rfl
  rw [he] at hlt
  change 2 * (C*C*(C*C)) - η * volume n * C ≤ 2 * volume n * r4_2D n A x y at hh
  change η * volume n * C < 2 * (C*C*(C*C)) at hlt
  apply fourfold_pos n A x y hx hy
  have hv : 0 ≤ 2 * volume n := Int.mul_nonneg (by omega) (int_sq_nonneg _)
  by_cases hp : 0 < r4_2D n A x y
  · exact hp
  have hz := Int.mul_le_mul_of_nonneg_left (by omega : r4_2D n A x y ≤ 0) hv
  rw [Int.mul_zero] at hz
  omega

end Erdos142.M03_2D_Bogolyubov

/-! ### Axiom checks -/
#print axioms Erdos142.M03_2D_Bogolyubov.cyc5_selfconj_bogolyubov_1line_lb
#print axioms Erdos142.M03_2D_Bogolyubov.f5_2d_parseval_and_large_spectrum
#print axioms Erdos142.M03_2D_Bogolyubov.f5_2d_fourfold_sumdiff_fourier_identity
#print axioms Erdos142.M03_2D_Bogolyubov.m03_2d_bogolyubov_subspace_inclusion
#print axioms Erdos142.M03_2D_Bogolyubov.m03_2d_transpose_symmetric_annihilator
#print axioms Erdos142.M03_2D_Bogolyubov.annihilator_subgroup
#print axioms Erdos142.M03_2D_Bogolyubov.annihilator_fourfold
