import Transfer

/-
Subgroup fibers over pairs of base-five words. Adapted from
A. S. Donahue's Gemini-assisted iteration 124 draft (module 119).
The finite sums and digit arithmetic come from module 127.
-/
open Erdos142.M03_2D_AlmostPeriodMassTransfer

namespace Erdos142.M03_2DSubspaceFiberGraph

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub; rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]
theorem f5Add_sub_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Sub n (f5Add n x y) y = x := by
  unfold f5Sub; rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]

structure IsSubgroup2D (n : Nat) (H : Nat → Nat → Bool) : Prop where
  zero_mem : H 0 0 = true
  add_mem  : ∀ h1 g1 h2 g2, h1 < 5 ^ n → g1 < 5 ^ n → h2 < 5 ^ n → g2 < 5 ^ n →
               H h1 g1 = true → H h2 g2 = true → H (f5Add n h1 h2) (f5Add n g1 g2) = true
  neg_mem  : ∀ h g, h < 5 ^ n → g < 5 ^ n → H h g = true → H (f5Neg n h) (f5Neg n g) = true

def projH (n : Nat) (H : Nat → Nat → Bool) (h : Nat) : Bool :=
  (List.range (5 ^ n)).any (fun g => H h g)

def card1D (n : Nat) (S : Nat → Bool) : Int :=
  intFinSum (fun x => if S x then 1 else 0) (5 ^ n)

def card2D (n : Nat) (H : Nat → Nat → Bool) : Int :=
  intFinSum (fun h => intFinSum (fun g => if H h g then 1 else 0) (5 ^ n)) (5 ^ n)

/-- Every nonempty fiber is a translate of the vertical kernel. -/

theorem m03_2d_subgroup_fiber_coset_uniformity (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H)
    (h g0 g : Nat) (hh : h < 5 ^ n) (hg0 : g0 < 5 ^ n) (hg : g < 5 ^ n) (hmem : H h g0 = true) :
    H h g = true ↔ H 0 (f5Sub n g g0) = true := by
  constructor
  · intro hhg
    have hneg := hH.neg_mem h g0 hh hg0 hmem
    have hadd := hH.add_mem h g (f5Neg n h) (f5Neg n g0) hh hg (f5Neg_lt n h) (f5Neg_lt n g0) hhg hneg
    rw [f5Add_neg_self] at hadd; exact hadd
  · intro hk
    have hadd := hH.add_mem 0 (f5Sub n g g0) h g0 (Nat.pow_pos (by omega)) (f5Add_lt n _ _) hh hg0 hk hmem
    rw [f5Add_comm n 0 h, f5Add_zero_right n h hh, f5Sub_add_cancel n g g0 hg] at hadd; exact hadd

/-- Count by projection and the vertical kernel. -/

theorem m03_2d_subgroup_rank_nullity_card_product (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H) :
    card2D n H = card1D n (projH n H) * card1D n (H 0) := by
  unfold card2D card1D
  rw [← intFinSum_mul_right]; apply intFinSum_congr (5 ^ n); intro h hh
  cases hp : projH n H h
  · simp only [Bool.false_eq_true, ite_false, Int.zero_mul]
    apply Eq.trans _ (intFinSum_zero (5^n))
    apply intFinSum_congr
    intro g hg
    cases he : H h g with
    | false => simp
    | true =>
      have hproj : projH n H h = true := List.any_eq_true.mpr ⟨g, List.mem_range.mpr hg, he⟩
      rw [hp] at hproj
      contradiction

  · simp only [ite_true, Int.one_mul]
    unfold projH at hp; rw [List.any_eq_true] at hp
    match hp with
    | ⟨g0, hg0m, hmem⟩ =>
      have hg0 := List.mem_range.mp hg0m
      rw [← intFinSum_f5_translate (fun g => if H 0 g then 1 else 0) n (f5Neg n g0)]
      apply intFinSum_congr
      intro g hg
      have hiff := m03_2d_subgroup_fiber_coset_uniformity n H hH h g0 g hh hg0 hg hmem
      unfold f5Sub at hiff
      simp only [hiff]

/-- Decompose the sum using translates of an arbitrary section. -/

theorem m03_2d_subgroup_graph_lift_sum_exact (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H)
    (s : Nat → Nat) (W : Nat → Nat → Int)
    (hsec : ∀ h, h < 5 ^ n → projH n H h = true → s h < 5 ^ n ∧ H h (s h) = true) :
    intFinSum (fun h => intFinSum (fun g => if H h g then W h g else 0) (5 ^ n)) (5 ^ n) =
    intFinSum (fun k => if H 0 k then intFinSum (fun h => if projH n H h then W h (f5Add n (s h) k) else 0) (5 ^ n) else 0) (5 ^ n) := by
  -- Exchange the order of summation.
  have hR_sw : intFinSum (fun k => if H 0 k then intFinSum (fun h => if projH n H h then W h (f5Add n (s h) k) else 0) (5 ^ n) else 0) (5 ^ n) =
      intFinSum (fun h => intFinSum (fun k => if projH n H h && H 0 k then W h (f5Add n (s h) k) else 0) (5 ^ n)) (5 ^ n) := by
    have h1 : ∀ k, (if H 0 k then intFinSum (fun h => if projH n H h then W h (f5Add n (s h) k) else 0) (5 ^ n) else 0) =
        intFinSum (fun h => if projH n H h && H 0 k then W h (f5Add n (s h) k) else 0) (5 ^ n) := by
      intro k; cases H 0 k
      · simp [intFinSum_zero]
      · simp
    rw [intFinSum_congr (5 ^ n) (fun k _ => h1 k), intFinSum_swap]
  rw [hR_sw]; apply intFinSum_congr (5 ^ n); intro h hh
  cases hp : projH n H h
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, intFinSum_zero]
    apply Eq.trans _ (intFinSum_zero (5^n))
    apply intFinSum_congr
    intro g hg
    cases he : H h g with
    | false => simp
    | true =>
      have hproj : projH n H h = true := List.any_eq_true.mpr ⟨g, List.mem_range.mpr hg, he⟩
      rw [hp] at hproj
      contradiction

  · simp only [Bool.true_and]
    have hs := hsec h hh hp
    rw [← intFinSum_f5_translate (fun g => if H h g then W h g else 0) n (s h)]
    apply intFinSum_congr (5 ^ n); intro k hk
    rw [f5Add_comm n k (s h)]
    have hiff := m03_2d_subgroup_fiber_coset_uniformity n H hH h (s h) (f5Add n (s h) k) hh hs.1 (f5Add_lt n _ _) hs.2
    have hc : f5Sub n (f5Add n (s h) k) (s h) = k := by
      rw [f5Add_comm n (s h) k, f5Add_sub_cancel n k (s h) hk]
    rw [hc] at hiff

    by_cases h1 : H h (f5Add n (s h) k) = true
    · simp [h1, hiff.mp h1]
    · have h2 : ¬(H 0 k = true) := fun hk' => h1 (hiff.mpr hk')
      simp [h1, h2]

/-- Some translate attains at least the mean section weight. -/

theorem m03_2d_subgroup_pigeonhole_hot_fiber_shift (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H)
    (s : Nat → Nat) (W : Nat → Nat → Int) (Δ : Int)
    (hsec : ∀ h, h < 5 ^ n → projH n H h = true → s h < 5 ^ n ∧ H h (s h) = true)
    (hΔ : Δ <= intFinSum (fun h => intFinSum (fun g => if H h g then W h g else 0) (5 ^ n)) (5 ^ n)) :
    ∃ k0, k0 < 5 ^ n ∧ H 0 k0 = true ∧
      Δ <= card1D n (H 0) * intFinSum (fun h => if projH n H h then W h (f5Add n (s h) k0) else 0) (5 ^ n) := by
  let val : Nat → Int := fun k => intFinSum (fun h => if projH n H h then W h (f5Add n (s h) k) else 0) (5 ^ n)
  -- The vertical kernel contains zero, so a maximizer exists.
  have hex_max : ∀ K, 0 < K → H 0 0 = true →
      ∃ k0, k0 < K ∧ H 0 k0 = true ∧ ∀ k, k < K → H 0 k = true → val k <= val k0 := by
    intro K; induction K with
    | zero => intro h; omega
    | succ r ih =>
      intro _ h00; cases r with
      | zero =>
        refine ⟨0, by omega, h00, ?_⟩
        intro k hk _
        have : k = 0 := by omega
        rw [this]
        exact Int.le_refl _
      | succ s' =>
        match ih (by omega) h00 with
        | ⟨k0, hk0, hmem0, hmax0⟩ =>
          by_cases hH_last : H 0 (s' + 1) = true
          · by_cases hcmp : val k0 <= val (s' + 1)
            · exact ⟨s' + 1, by omega, hH_last, fun k hk hHk => by
                by_cases he : k = s' + 1; · subst he; exact Int.le_refl _
                · exact Int.le_trans (hmax0 k (by omega) hHk) hcmp⟩
            · exact ⟨k0, by omega, hmem0, fun k hk hHk => by
                by_cases he : k = s' + 1; · subst he; omega
                · exact hmax0 k (by omega) hHk⟩
          · exact ⟨k0, by omega, hmem0, fun k hk hHk => by
              by_cases he : k = s' + 1; · subst he; exact absurd hHk hH_last
              · exact hmax0 k (by omega) hHk⟩
  match hex_max (5 ^ n) (Nat.pow_pos (by omega)) hH.zero_mem with
  | ⟨k0, hk0, hmem0, hmax⟩ =>
    refine ⟨k0, hk0, hmem0, ?_⟩
    rw [m03_2d_subgroup_graph_lift_sum_exact n H hH s W hsec] at hΔ
    have hub : intFinSum (fun k => if H 0 k then val k else 0) (5 ^ n) <= card1D n (H 0) * val k0 := by
      unfold card1D; rw [← intFinSum_mul_right]
      apply intFinSum_mono (5 ^ n); intro k hk
      by_cases hHk : H 0 k = true
      · simp only [hHk, ite_true, Int.one_mul]; exact hmax k hk hHk
      · simp [hHk]
    exact Int.le_trans hΔ hub

/-- A section always exists as a function. This proof supplies no additivity. -/
theorem section_exists (n : Nat) (H : Nat → Nat → Bool) :
    ∃ s : Nat → Nat, ∀ h, h < 5^n → projH n H h = true → s h < 5^n ∧ H h (s h) = true := by
  have hex : ∀ h, ∃ g, h < 5^n → projH n H h = true → g < 5^n ∧ H h g = true := by
    intro h
    cases he : projH n H h with
    | false => exact ⟨0, fun _ hx => by contradiction⟩
    | true =>
      unfold projH at he
      obtain ⟨g, hg, hm⟩ := List.any_eq_true.mp he
      exact ⟨g, fun _ _ => ⟨List.mem_range.mp hg, hm⟩⟩
  exact ⟨fun h => Classical.choose (hex h), fun h => Classical.choose_spec (hex h)⟩

/-- Direct application to a translated coset sum in the notation of Transfer. -/
theorem translate_graph_bound (n : Nat) (H : Nat → Nat → Bool) (hH : Subgroup2D n H)
    (s : Nat → Nat) (hsec : ∀ h, h < 5 ^ n → projH n H h = true → s h < 5 ^ n ∧ H h (s h) = true)
    (W : Nat → Nat → Int) (x y : Nat) :
    ∃ k, k < 5 ^ n ∧ H 0 k = true ∧
      smoothH n H W x y ≤ card1D n (H 0) *
        intFinSum (fun h => if projH n H h then W (f5Add n x h)
          (f5Add n y (f5Add n (s h) k)) else 0) (5 ^ n) := by
  exact m03_2d_subgroup_pigeonhole_hot_fiber_shift n H ⟨hH.zero, hH.add, hH.neg⟩ s
    (fun h g => W (f5Add n x h) (f5Add n y g)) _ hsec (Int.le_refl _)

end Erdos142.M03_2DSubspaceFiberGraph

/-! ### Axiom checks -/
#print axioms Erdos142.M03_2DSubspaceFiberGraph.m03_2d_subgroup_fiber_coset_uniformity
#print axioms Erdos142.M03_2DSubspaceFiberGraph.m03_2d_subgroup_rank_nullity_card_product
#print axioms Erdos142.M03_2DSubspaceFiberGraph.m03_2d_subgroup_graph_lift_sum_exact
#print axioms Erdos142.M03_2DSubspaceFiberGraph.m03_2d_subgroup_pigeonhole_hot_fiber_shift
#print axioms Erdos142.M03_2DSubspaceFiberGraph.section_exists
#print axioms Erdos142.M03_2DSubspaceFiberGraph.translate_graph_bound
