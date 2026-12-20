import Transfer

/-
Four finite counting estimates on a product of base-five vector spaces.
Adapted from A. S. Donahue's Gemini-assisted iteration 122 draft
(module 117). The proof of the Ruzsa triangle inequality below uses
a pointwise convolution estimate. Finite sums come from module 127.
-/

open Erdos142.M03_2D_AlmostPeriodMassTransfer

namespace Erdos142.M03_2D_BSG_Ruzsa
/-! ### Difference counts -/

def ind2D (S : Nat → Nat → Bool) (h g : Nat) : Int := if S h g then 1 else 0
def card2D (n : Nat) (S : Nat → Nat → Bool) : Int :=
  intFinSum (fun h => intFinSum (fun g => ind2D S h g) (5 ^ n)) (5 ^ n)
def rDiff2D (n : Nat) (S : Nat → Nat → Bool) (dh dg : Nat) : Int :=
  intFinSum (fun h1 => intFinSum (fun g1 => ind2D S h1 g1 * ind2D S (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)
def E_add2D_set (n : Nat) (S : Nat → Nat → Bool) : Int :=
  intFinSum (fun dh => intFinSum (fun dg => rDiff2D n S dh dg * rDiff2D n S dh dg) (5 ^ n)) (5 ^ n)

theorem ind2D_nonneg (S : Nat → Nat → Bool) (h g : Nat) : 0 <= ind2D S h g := by unfold ind2D; cases S h g <;> simp
theorem ind2D_le_one (S : Nat → Nat → Bool) (h g : Nat) : ind2D S h g <= 1 := by unfold ind2D; cases S h g <;> simp

theorem rDiff2D_bounds (n : Nat) (S : Nat → Nat → Bool) (dh dg : Nat) :
    0 <= rDiff2D n S dh dg ∧ rDiff2D n S dh dg <= card2D n S := by
  constructor
  · exact intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => Int.mul_nonneg (ind2D_nonneg _ _ _) (ind2D_nonneg _ _ _)))
  · unfold rDiff2D card2D
    apply intFinSum_mono (5 ^ n); intro h1 _; apply intFinSum_mono (5 ^ n); intro g1 _
    have hp := ind2D_nonneg S h1 g1; have h2 := ind2D_le_one S (f5Add n h1 dh) (f5Add n g1 dg)
    have hm := Int.mul_le_mul_of_nonneg_left h2 hp; grind

/-- Number of first points in A whose translate belongs to B. -/
def cross (n : Nat) (A B : Nat → Nat → Bool) (x y : Nat) : Int :=
  intFinSum (fun u => intFinSum (fun v => ind2D A u v *
    ind2D B (f5Add n u x) (f5Add n v y)) (5 ^ n)) (5 ^ n)

theorem cross_sum (n : Nat) (A B : Nat → Nat → Bool) :
    intFinSum (fun x => intFinSum (fun y => cross n A B x y) (5 ^ n)) (5 ^ n) =
      card2D n A * card2D n B := by
  unfold cross card2D

  have hsw : ∀ dh, intFinSum (fun dg => intFinSum (fun h1 => intFinSum (fun g1 => ind2D A h1 g1 * ind2D B (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun dg => ind2D A h1 g1 * ind2D B (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro dh; rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro h1 _; rw [intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) (fun dh _ => hsw dh), intFinSum_swap]
  have h1 : ∀ h1, intFinSum (fun dh => intFinSum (fun g1 => intFinSum (fun dg => ind2D A h1 g1 * ind2D B (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun g1 => ind2D A h1 g1) (5 ^ n) * intFinSum (fun h2 => intFinSum (fun g2 => ind2D B h2 g2) (5 ^ n)) (5 ^ n) := by
    intro h1; rw [intFinSum_swap]
    have h2 : ∀ g1, intFinSum (fun dh => intFinSum (fun dg => ind2D A h1 g1 * ind2D B (f5Add n h1 dh) (f5Add n g1 dg)) (5 ^ n)) (5 ^ n) =
        ind2D A h1 g1 * intFinSum (fun h2 => intFinSum (fun g2 => ind2D B h2 g2) (5 ^ n)) (5 ^ n) := by
      intro g1
      rw [intFinSum_congr (5 ^ n) (fun dh _ => by
        rw [intFinSum_mul_left, intFinSum_congr (5 ^ n) (fun dg _ => by rw [f5Add_comm n g1 dg]),
            intFinSum_f5_translate (fun g2 => ind2D B (f5Add n h1 dh) g2) n g1]),
        intFinSum_mul_left]
      congr 1; rw [intFinSum_congr (5 ^ n) (fun dh _ => by rw [f5Add_comm n h1 dh])]
      exact intFinSum_f5_translate (fun h2 => intFinSum (fun g2 => ind2D B h2 g2) (5 ^ n)) n h1
    rw [intFinSum_congr (5 ^ n) (fun g1 _ => h2 g1), intFinSum_mul_right]
  rw [intFinSum_congr (5 ^ n) (fun u _ => h1 u), intFinSum_mul_right]

theorem sum_rDiff2D_eq_card_sq (n : Nat) (S : Nat → Nat → Bool) :
    intFinSum (fun dh => intFinSum (fun dg => rDiff2D n S dh dg) (5 ^ n)) (5 ^ n) =
      card2D n S * card2D n S := cross_sum n S S

/-- Above-threshold differences carry at least half the energy. -/

theorem m03_2d_popular_diff_energy_and_card_floor (n : Nat) (S : Nat → Nat → Bool) (τ : Int)
    (hτ : 2 * τ * (card2D n S * card2D n S) <= E_add2D_set n S) :
    let P : Nat → Nat → Bool := fun dh dg => decide (τ < rDiff2D n S dh dg)
    E_add2D_set n S <= 2 * intFinSum (fun dh => intFinSum (fun dg => if P dh dg then rDiff2D n S dh dg * rDiff2D n S dh dg else 0) (5 ^ n)) (5 ^ n) ∧
    E_add2D_set n S <= 2 * (card2D n S * card2D n S) * card2D n P := by
  intro P
  have hE_nn : 0 <= E_add2D_set n S := intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
  have hsplit : E_add2D_set n S =
      intFinSum (fun dh => intFinSum (fun dg => if P dh dg then rDiff2D n S dh dg * rDiff2D n S dh dg else 0) (5 ^ n)) (5 ^ n) +
      intFinSum (fun dh => intFinSum (fun dg => if P dh dg then 0 else rDiff2D n S dh dg * rDiff2D n S dh dg) (5 ^ n)) (5 ^ n) := by
    unfold E_add2D_set
    rw [← intFinSum_add]; apply intFinSum_congr (5 ^ n); intro dh _
    rw [← intFinSum_add]; apply intFinSum_congr (5 ^ n); intro dg _
    cases P dh dg <;> simp
  have hpart1 : E_add2D_set n S <=
      2 * intFinSum (fun dh => intFinSum (fun dg => if P dh dg then rDiff2D n S dh dg * rDiff2D n S dh dg else 0) (5 ^ n)) (5 ^ n) := by
    by_cases hτ_nn : 0 <= τ
    · have hlo : intFinSum (fun dh => intFinSum (fun dg => if P dh dg then 0 else rDiff2D n S dh dg * rDiff2D n S dh dg) (5 ^ n)) (5 ^ n) <=
                 τ * (card2D n S * card2D n S) := by
        rw [← sum_rDiff2D_eq_card_sq n S, ← intFinSum_mul_left]
        apply intFinSum_mono (5 ^ n); intro dh _; rw [← intFinSum_mul_left]; apply intFinSum_mono (5 ^ n); intro dg _
        have hnn := (rDiff2D_bounds n S dh dg).1
        unfold P; by_cases hlt : τ < rDiff2D n S dh dg
        · simp only [decide_eq_true hlt, ite_true]; exact Int.mul_nonneg hτ_nn hnn
        · simp only [decide_eq_false hlt]
          have hle : rDiff2D n S dh dg <= τ := by omega
          exact Int.mul_le_mul_of_nonneg_right hle hnn
      rw [Int.mul_assoc] at hτ
      omega
    · have hlo0 : intFinSum (fun dh => intFinSum (fun dg => if P dh dg then 0 else rDiff2D n S dh dg * rDiff2D n S dh dg) (5 ^ n)) (5 ^ n) = 0 := by
        apply Eq.trans _ (intFinSum_zero (5^n))
        apply intFinSum_congr
        intro dh _
        apply Eq.trans _ (intFinSum_zero (5^n))
        apply intFinSum_congr
        intro dg _
        have hnn := (rDiff2D_bounds n S dh dg).1
        have hlt : τ < rDiff2D n S dh dg := by omega
        simp [P, hlt]

      omega
  refine ⟨hpart1, ?_⟩
  have hS_ub : intFinSum (fun dh => intFinSum (fun dg => if P dh dg then rDiff2D n S dh dg * rDiff2D n S dh dg else 0) (5 ^ n)) (5 ^ n) <=
               (card2D n S * card2D n S) * card2D n P := by
    unfold card2D ind2D
    rw [← intFinSum_mul_left]; apply intFinSum_mono (5 ^ n); intro dh _
    rw [← intFinSum_mul_left]; apply intFinSum_mono (5 ^ n); intro dg _
    have hb := rDiff2D_bounds n S dh dg
    cases P dh dg
    · simp
    · simp only [ite_true, Int.mul_one]
      exact Int.mul_le_mul hb.2 hb.2 hb.1 (Int.le_trans hb.1 hb.2)
  rw [Int.mul_assoc]
  exact Int.le_trans hpart1 (Int.mul_le_mul_of_nonneg_left hS_ub (by omega))

/-! ### Two-path counts -/

def degR (n : Nat) (E : Nat → Nat → Nat → Nat → Bool) (z1 z2 : Nat) : Int :=
  intFinSum (fun u1 => intFinSum (fun u2 => if E u1 u2 z1 z2 then 1 else 0) (5 ^ n)) (5 ^ n)

def codegL (n : Nat) (E : Nat → Nat → Nat → Nat → Bool) (u1 u2 v1 v2 : Nat) : Int :=
  intFinSum (fun z1 => intFinSum (fun z2 => if E u1 u2 z1 z2 && E v1 v2 z1 z2 then 1 else 0) (5 ^ n)) (5 ^ n)

/-- Count ordered pairs of incident edges by their common right endpoint. -/

theorem m03_2d_bipartite_twopath_cs_lower (n : Nat) (E : Nat → Nat → Nat → Nat → Bool) (R : Nat → Nat → Bool)
    (hR_supp : ∀ u1 u2 z1 z2, u1 < 5 ^ n → u2 < 5 ^ n → z1 < 5 ^ n → z2 < 5 ^ n → E u1 u2 z1 z2 = true → R z1 z2 = true) :
    let sumCodeg := intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 => codegL n E u1 u2 v1 v2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)
    let sumDeg := intFinSum (fun z1 => intFinSum (fun z2 => degR n E z1 z2) (5 ^ n)) (5 ^ n)
    sumCodeg = intFinSum (fun z1 => intFinSum (fun z2 => degR n E z1 z2 * degR n E z1 z2) (5 ^ n)) (5 ^ n) ∧
    sumDeg * sumDeg <= card2D n R * sumCodeg := by
  intro sumCodeg sumDeg
  have hdc : sumCodeg = intFinSum (fun z1 => intFinSum (fun z2 => degR n E z1 z2 * degR n E z1 z2) (5 ^ n)) (5 ^ n) := by
    have hsq : ∀ z1 z2, degR n E z1 z2 * degR n E z1 z2 =
        intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 =>
          if E u1 u2 z1 z2 && E v1 v2 z1 z2 then (1 : Int) else 0) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro z1 z2; unfold degR; rw [← intFinSum_mul_right]
      apply intFinSum_congr (5 ^ n); intro u1 _; rw [← intFinSum_mul_right]
      apply intFinSum_congr (5 ^ n); intro u2 _; rw [← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n); intro v1 _; rw [← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n); intro v2 _
      cases E u1 u2 z1 z2 <;> cases E v1 v2 z1 z2 <;> simp
    rw [intFinSum_congr (5 ^ n) (fun z1 _ => intFinSum_congr (5 ^ n) (fun z2 _ => hsq z1 z2))]
    -- Move the right endpoint inside the sum over pairs of left endpoints.
    have hsw4 : ∀ (F : Nat → Nat → Nat → Nat → Nat → Int),
        intFinSum (fun z => intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 => F z u1 u2 v1 v2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        intFinSum (fun u1 => intFinSum (fun u2 => intFinSum (fun v1 => intFinSum (fun v2 => intFinSum (fun z => F z u1 u2 v1 v2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro F; rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro u1 _
      rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro u2 _
      rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro v1 _; rw [intFinSum_swap]
    rw [intFinSum_congr (5 ^ n) (fun z1 _ => hsw4 _), hsw4]; rfl
  refine ⟨hdc, ?_⟩; rw [hdc]
  have hdeg_supp : ∀ z1 z2, z1 < 5 ^ n → z2 < 5 ^ n → degR n E z1 z2 = ind2D R z1 z2 * degR n E z1 z2 := by
    intro z1 z2 hz1 hz2; unfold ind2D; cases hR : R z1 z2
    · simp only [Bool.false_eq_true, ite_false, Int.zero_mul]; unfold degR
      apply Eq.trans _ (intFinSum_zero (5^n))
      apply intFinSum_congr
      intro u1 hu1
      apply Eq.trans _ (intFinSum_zero (5^n))
      apply intFinSum_congr
      intro u2 hu2
      cases hE : E u1 u2 z1 z2 with
      | false => simp
      | true =>
        have hh := hR_supp u1 u2 z1 z2 hu1 hu2 hz1 hz2 hE
        rw [hR] at hh
        contradiction

    · simp
  have hcs := int_cs_2d (ind2D R) (degR n E) (5 ^ n) (5 ^ n)
  have hL : intFinSum (fun z1 => intFinSum (fun z2 => ind2D R z1 z2 * degR n E z1 z2) (5 ^ n)) (5 ^ n) = sumDeg :=
    intFinSum_congr (5 ^ n) (fun z1 hz1 => intFinSum_congr (5 ^ n) (fun z2 hz2 => (hdeg_supp z1 z2 hz1 hz2).symm))
  have hR_sq : intFinSum (fun z1 => intFinSum (fun z2 => ind2D R z1 z2 * ind2D R z1 z2) (5 ^ n)) (5 ^ n) = card2D n R :=
    intFinSum_congr (5 ^ n) (fun z1 _ => intFinSum_congr (5 ^ n) (fun z2 _ => by unfold ind2D; cases R z1 z2 <;> simp))
  rw [hL, hR_sq] at hcs; exact hcs

/-! ### Difference sets -/

private theorem sub_twice (n a b : Nat) (hb : b < 5^n) : f5Sub n a (f5Sub n a b) = b := by
  unfold f5Sub
  have h : f5Add n (f5Add n a (f5Neg n b)) b = f5Add n a 0 := by
    rw [f5Add_assoc, f5Add_comm n (f5Neg n b) b, f5Add_neg_self]
  have h1 : f5Add n (f5Add n a (f5Neg n b)) b = f5Add n a 0 := h
  let c := f5Add n a (f5Neg n b)
  have h2 : f5Add n (f5Add n c b) (f5Neg n c) = b := by
    rw [f5Add_comm n c b, f5Add_assoc, f5Add_neg_self, f5Add_zero_right n b hb]
  unfold c at h2
  rw [h1] at h2
  rw [f5Add_assoc, f5Add_comm n 0, f5Add_zero_right n _ (f5Neg_lt n _)] at h2
  exact h2

def diffSet2D (n : Nat) (A B : Nat → Nat → Bool) (x y : Nat) : Bool :=
  (List.range (5 ^ n)).any (fun a1 => (List.range (5 ^ n)).any (fun a2 =>
    A a1 a2 && B (f5Sub n a1 x) (f5Sub n a2 y)))

theorem diffSet2D_mem_of (n : Nat) (A B : Nat → Nat → Bool) (a1 a2 b1 b2 : Nat)
    (ha1 : a1 < 5 ^ n) (ha2 : a2 < 5 ^ n) (hb1 : b1 < 5 ^ n) (hb2 : b2 < 5 ^ n)
    (hA : A a1 a2 = true) (hB : B b1 b2 = true) :
    diffSet2D n A B (f5Sub n a1 b1) (f5Sub n a2 b2) = true := by
  unfold diffSet2D; rw [List.any_eq_true]
  refine ⟨a1, List.mem_range.mpr ha1, ?_⟩
  rw [List.any_eq_true]; refine ⟨a2, List.mem_range.mpr ha2, ?_⟩
  rw [sub_twice n a1 b1 hb1, sub_twice n a2 b2 hb2, hA, hB]; rfl

theorem diffSet2D_exists (n : Nat) (A B : Nat → Nat → Bool) (x y : Nat)
    (hx : x < 5 ^ n) (hy : y < 5 ^ n) (h : diffSet2D n A B x y = true) :
    ∃ a1 a2 b1 b2, a1 < 5 ^ n ∧ a2 < 5 ^ n ∧ b1 < 5 ^ n ∧ b2 < 5 ^ n ∧
      A a1 a2 = true ∧ B b1 b2 = true ∧ f5Sub n a1 b1 = x ∧ f5Sub n a2 b2 = y := by
  unfold diffSet2D at h; rw [List.any_eq_true] at h
  match h with
  | ⟨a1, ha1m, h2⟩ =>
    rw [List.any_eq_true] at h2
    match h2 with
    | ⟨a2, ha2m, hab⟩ =>
      simp only [Bool.and_eq_true] at hab
      have ha1 := List.mem_range.mp ha1m; have ha2 := List.mem_range.mp ha2m
      refine ⟨a1, a2, f5Sub n a1 x, f5Sub n a2 y, ha1, ha2, f5Add_lt n _ _, f5Add_lt n _ _, hab.1, hab.2, ?_, ?_⟩
      · exact sub_twice n a1 x hx
      · exact sub_twice n a2 y hy

private theorem shift_mem (n a b c : Nat) (ha : a < 5 ^ n) :
    f5Add n (f5Sub n a b) (f5Sub n b c) = f5Sub n a c := by
  unfold f5Sub
  rw [← f5Add_assoc, f5Add_assoc n a (f5Neg n b) b, f5Add_comm n (f5Neg n b) b,
      f5Add_neg_self, f5Add_zero_right n a ha]

private theorem cross_nonneg (n : Nat) (A B : Nat → Nat → Bool) (x y : Nat) :
    0 ≤ cross n A B x y :=
  intFinSum_nonneg _ (fun _ _ => intFinSum_nonneg _ (fun _ _ =>
    Int.mul_nonneg (ind2D_nonneg _ _ _) (ind2D_nonneg _ _ _)))

/-- Ruzsa's triangle inequality via a lower bound at each difference. -/

theorem m03_2d_ruzsa_triangle_inequality (n : Nat) (A B C : Nat → Nat → Bool) :
    card2D n A * card2D n (diffSet2D n B C) <=
    card2D n (diffSet2D n A B) * card2D n (diffSet2D n A C) := by
  let U := diffSet2D n A B
  let V := diffSet2D n A C
  have hpt : ∀ x y, x < 5^n → y < 5^n →
      card2D n A * ind2D (diffSet2D n B C) x y ≤ cross n U V x y := by
    intro x y hx hy
    unfold ind2D
    cases h : diffSet2D n B C x y with
    | false => simpa using cross_nonneg n U V x y
    | true =>
      simp only [ite_true, Int.mul_one]
      obtain ⟨b, b', c, c', hb, hb', hc, hc', hB, hC, ex, ey⟩ := diffSet2D_exists n B C x y hx hy h
      unfold cross card2D
      rw [← intFinSum_f5_translate
        (fun u => intFinSum (fun v => ind2D U u v * ind2D V (f5Add n u x) (f5Add n v y)) (5^n))
        n (f5Neg n b)]
      apply intFinSum_mono
      intro a ha
      rw [← intFinSum_f5_translate
        (fun v => ind2D U (f5Add n a (f5Neg n b)) v * ind2D V (f5Add n (f5Add n a (f5Neg n b)) x) (f5Add n v y))
        n (f5Neg n b')]
      apply intFinSum_mono
      intro a' ha'
      cases hA : A a a' with
      | false =>
        have hz : ind2D A a a' = 0 := by simp [ind2D, hA]
        rw [hz]
        exact Int.mul_nonneg (ind2D_nonneg _ _ _) (ind2D_nonneg _ _ _)
      | true =>
        change ind2D A a a' ≤ ind2D U (f5Sub n a b) (f5Sub n a' b') *
          ind2D V (f5Add n (f5Sub n a b) x) (f5Add n (f5Sub n a' b') y)
        rw [← ex, ← ey, shift_mem n a b c ha, shift_mem n a' b' c' ha']
        have hu := diffSet2D_mem_of n A B a a' b b' ha ha' hb hb' hA hB
        have hv := diffSet2D_mem_of n A C a a' c c' ha ha' hc hc' hA hC
        simp [ind2D, U, V, hA, hu, hv]
  rw [← cross_sum n (diffSet2D n A B) (diffSet2D n A C)]
  have hs := intFinSum_mono (5^n) (fun x hx => intFinSum_mono (5^n) (fun y hy => hpt x y hx hy))
  simp only [intFinSum_mul_left] at hs
  exact hs

/-- Support-size lower bound from the difference energy. -/

theorem m03_2d_symmetric_diffset_card_floor (n : Nat) (S : Nat → Nat → Bool) :
    (card2D n S * card2D n S) * (card2D n S * card2D n S) <=
    card2D n (diffSet2D n S S) * E_add2D_set n S := by
  let D := diffSet2D n S S
  have hsupport : ∀ x y, x < 5^n → y < 5^n →
      ind2D D x y * rDiff2D n S x y = rDiff2D n S x y := by
    intro x y hx hy
    unfold rDiff2D
    rw [← intFinSum_mul_left]
    apply intFinSum_congr
    intro a ha
    rw [← intFinSum_mul_left]
    apply intFinSum_congr
    intro b hb
    cases h1 : S a b with
    | false => simp [ind2D, h1]
    | true =>
      cases h2 : S (f5Add n a x) (f5Add n b y) with
      | false => simp [ind2D, h2]
      | true =>
        have h := diffSet2D_mem_of n S S _ _ a b (f5Add_lt n a x) (f5Add_lt n b y) ha hb h2 h1
        have shift : ∀ u v, v < 5^n → f5Sub n (f5Add n u v) u = v := by
          intro u v hv
          unfold f5Sub
          rw [f5Add_comm n u v, f5Add_assoc, f5Add_neg_self, f5Add_zero_right n v hv]
        rw [shift a x hx, shift b y hy] at h
        simp [D, ind2D, h]
  have hcs := int_cs_2d (ind2D D) (rDiff2D n S) (5^n) (5^n)
  have hI : ∀ x y, ind2D D x y * ind2D D x y = ind2D D x y := by
    intro x y
    unfold ind2D
    cases D x y <;> simp
  rw [intFinSum_congr _ (fun x hx => intFinSum_congr _ (fun y hy => hsupport x y hx hy)),
    sum_rDiff2D_eq_card_sq] at hcs
  simp only [hI] at hcs
  exact hcs

end Erdos142.M03_2D_BSG_Ruzsa

/-! ### Axiom checks -/
#print axioms Erdos142.M03_2D_BSG_Ruzsa.m03_2d_popular_diff_energy_and_card_floor
#print axioms Erdos142.M03_2D_BSG_Ruzsa.m03_2d_bipartite_twopath_cs_lower
#print axioms Erdos142.M03_2D_BSG_Ruzsa.m03_2d_ruzsa_triangle_inequality
#print axioms Erdos142.M03_2D_BSG_Ruzsa.m03_2d_symmetric_diffset_card_floor
