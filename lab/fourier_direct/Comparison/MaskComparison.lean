import UnconditionalLasserre.MainBarrier

/-!
Two-sided comparison for the P28 Fourier profile at an arbitrary positive order.
The Gram and overlap expansion below is extracted from MainBarrier.lean
(SHA-256 08b038d161ad98ceb74b3ac8b7443a05aa4e45397d3cc8e6be6595577614c1bb).
We remove empty wings before counting panels. This retains all active rows,
including the constant term, without any assumption on the raw energy.
-/

namespace UnconditionalLasserre

open scoped BigOperators

private lemma wing_sum (d : ℕ) (f : ℕ → ℝ) (B : ℝ) (hf : f 0 = 0)
    (hb : ∀ i, i ≤ d → |f i| ≤ B) :
    |∑ i ∈ Finset.range (d+1), f i| ≤ (d : ℝ) * B := by
  rw [Finset.sum_range_succ', hf, add_zero]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range d, B :=
      Finset.sum_le_sum (fun i hi => hb (i+1) (Finset.mem_range.mp hi))
    _ = _ := by simp

theorem wing_count (r : ℕ) :
    ∑ s ∈ Finset.range (r+1), (((r-s : ℕ) : ℝ))^2 =
      (r : ℝ) * (r+1) * (2*r+1) / 6 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih, Nat.cast_succ]
    ring

private lemma bound_panels (r : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (B : ℝ) (hn : 0 ≤ B)
    (hz : ∀ s m l, m = 0 ∨ l = 0 → f s m l = 0)
    (hb : ∀ s m l, s + m ≤ r → s + l ≤ r → |f s m l| ≤ B) :
    |∑ s ∈ Finset.range (r+1), ∑ m ∈ Finset.range (r+1-s),
      ∑ l ∈ Finset.range (r+1-s), f s m l| ≤ ((r : ℝ)+1)^3 / 3 * B := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ s ∈ Finset.range (r+1), ((r-s : ℕ) : ℝ)^2 * B := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hsr := Finset.mem_range.mp hs
      rw [show r + 1 - s = r - s + 1 by omega, sq, mul_assoc]
      refine wing_sum (r-s) (fun m => ∑ l ∈ Finset.range (r-s+1), f s m l)
        ((↑(r-s : ℕ) : ℝ) * B) ?_ ?_
      · exact Finset.sum_eq_zero fun l _ => hz s 0 l (.inl rfl)
      · intro m hm
        apply wing_sum (r-s) (f s m) B (hz s m 0 (.inr rfl))
        exact fun l hl => hb s m l (by omega) (by omega)
    _ ≤ _ := by
      rw [← Finset.sum_mul, wing_count]
      apply mul_le_mul_of_nonneg_right _ hn
      nlinarith [sq_nonneg (r : ℝ), Nat.cast_nonneg (α := ℝ) r]

variable {q n : ℕ}

noncomputable def rawForm [Fact q.Prime] (V : Finset (Fin n → ZMod q)) (r : ℕ)
    (a : Finset (Fin n → ZMod q) → ℝ) : ℝ :=
  let idx := V.powerset.filter (fun I => I.card ≤ r)
  expectAll r (fun t ζ ω =>
    ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)

noncomputable def maskedForm [Fact q.Prime] (V : Finset (Fin n → ZMod q)) (r : ℕ)
    (a : Finset (Fin n → ZMod q) → ℝ) : ℝ :=
  let idx := V.powerset.filter (fun I => I.card ≤ r)
  ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (maskedMoment r (I ∪ J) : ℝ)

set_option maxHeartbeats 1200000 in
theorem masked_error [Fact q.Prime] (hq2 : q ≠ 2)
    (V : Finset (Fin n → ZMod q)) {r : ℕ} (hr : 1 ≤ r)
    (a : Finset (Fin n → ZMod q) → ℝ) (active : ∀ I, has3AP I → a I = 0) :
    |rawForm V r a - maskedForm V r a| ≤ rawForm V r a / 6 := by
  classical
  let idx := V.powerset.filter (fun I => I.card ≤ r)
  have hp_pos : (0 : ℝ) < p_rat r := by exact_mod_cast p_rat_pos hr
  have hp_ne : (p_rat r : ℝ) ≠ 0 := ne_of_gt hp_pos
  let Q := expectAll r (fun t ζ ω =>
    ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
  let Qstar := ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (maskedMoment r (I ∪ J) : ℝ)
  have hQ_nonneg : 0 ≤ Q := by
    refine expectAll_nonneg r _ (fun tIdx ζ ω => ?_)
    have hf_ne : ∀ v ∈ V, fProfile r tIdx ζ ω v ≠ 0 := fun v _ => by
      linarith [(fProfile_bounds hr tIdx ζ ω v).1]
    unfold uProfile
    rw [gram_overlap_identity V r hp_ne (fProfile r tIdx ζ ω) hf_ne a]
    refine Finset.sum_nonneg (fun H _ => ?_)
    have hprod_pos : 0 ≤ ∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h)) :=
      Finset.prod_nonneg (fun h _ => by linarith [(fProfile_mul_one_sub_bounds hr tIdx ζ ω h).1])
    positivity
  -- Express Q - Qstar as sum over (s, m, l) via masked_tuple_expansion
  have hdiff :
      Q - Qstar =
      ∑ s ∈ Finset.range (r + 1),
        ∑ m ∈ Finset.range (r + 1 - s),
          ∑ l ∈ Finset.range (r + 1 - s),
            ((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) *
              expectAll r (fun tIdx ζ ω =>
                ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                  if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
                    bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
                      (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
                      (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
                      (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
                  else 0) := by
    have hQstar_exp : Qstar = expectAll r (fun t ζ ω =>
        ∑ I ∈ idx, ∑ J ∈ idx,
          if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) := by
      unfold Qstar
      have hterm : ∀ I ∈ idx, ∀ J ∈ idx,
          a I * a J * (maskedMoment r (I ∪ J) : ℝ) =
          expectAll r (fun t ζ ω =>
            if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) := by
        intro I _ J _
        by_cases hIJ : has3AP (I ∪ J)
        · simp [hIJ, maskedMoment_zero_of_has3AP r hIJ, expectAll_const]
        · simp only [hIJ, ↓reduceIte, maskedMoment, rawMoment_eq]
          rw [expectAll_const_mul]
      rw [Finset.sum_congr rfl (fun I hI => Finset.sum_congr rfl (fun J hJ => hterm I hI J hJ))]
      -- Pull expectAll outside finite sums
      have hexp_sum : ∀ {α' : Type} (s' : Finset α')
          (F : α' → Fin (r + 1) → (Fin r → Fin 4) → (Fin r → (Fin n → ZMod q)) → ℝ),
          ∑ i ∈ s', expectAll r (F i) = expectAll r (fun t ζ ω => ∑ i ∈ s', F i t ζ ω) := by
        intro α' s' F
        induction s' using Finset.induction_on with
        | empty => simp [expectAll_const]
        | insert x s' hx ih =>
          rw [Finset.sum_insert hx, ih, ← expectAll_add]
          simp [Finset.sum_insert hx]
      have hstep1 : ∀ I ∈ idx,
          ∑ J ∈ idx, expectAll r (fun t ζ ω =>
            if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) =
          expectAll r (fun t ζ ω =>
            ∑ J ∈ idx, if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) :=
        fun I _ => hexp_sum idx (fun J t ζ ω =>
          if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
      rw [Finset.sum_congr rfl hstep1]
      exact hexp_sum idx (fun I t ζ ω =>
        ∑ J ∈ idx, if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
    rw [hQstar_exp, ← expectAll_sub]
    have hsub_in : ∀ tIdx ζ ω,
        (∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v) -
        (∑ I ∈ idx, ∑ J ∈ idx, if has3AP (I ∪ J) then 0 else a I * a J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v) =
        ∑ I ∈ idx, ∑ J ∈ idx,
          if has3AP (I ∪ J) then a I * a J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v else 0 := by
      intro tIdx ζ ω
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun J _ => by split_ifs <;> ring)
    simp_rw [hsub_in]
    have htupl : ∀ tIdx ζ ω,
        (∑ I ∈ idx, ∑ J ∈ idx,
          if has3AP (I ∪ J) then a I * a J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v else 0) =
        ∑ s ∈ Finset.range (r + 1),
          ∑ m ∈ Finset.range (r + 1 - s),
            ∑ l ∈ Finset.range (r + 1 - s),
              ((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) *
                ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                  if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
                    bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
                      (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
                      (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
                      (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
                  else 0 := by
      intro tIdx ζ ω
      have hf_ne : ∀ v ∈ V, fProfile r tIdx ζ ω v ≠ 0 := fun v _ => by
        linarith [(fProfile_bounds hr tIdx ζ ω v).1]
      exact masked_tuple_expansion V r hp_ne (fProfile r tIdx ζ ω) hf_ne a (fun I J => has3AP (I ∪ J))
    simp_rw [htupl]
    have hexp_sum : ∀ {α' : Type} (s' : Finset α')
        (F : α' → Fin (r + 1) → (Fin r → Fin 4) → (Fin r → (Fin n → ZMod q)) → ℝ),
        expectAll r (fun t ζ ω => ∑ i ∈ s', F i t ζ ω) = ∑ i ∈ s', expectAll r (F i) := by
      intro α' s' F
      induction s' using Finset.induction_on with
      | empty => simp [expectAll_const]
      | insert x s' hx ih =>
        simp_rw [Finset.sum_insert hx]
        rw [expectAll_add, ih]
    rw [hexp_sum (Finset.range (r + 1))]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [hexp_sum (Finset.range (r + 1 - s))]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hexp_sum (Finset.range (r + 1 - s))]
    refine Finset.sum_congr rfl (fun l _ => expectAll_const_mul _ _ _)
  -- Bound |Q - Qstar| ≤ Q / 6!
  have habs_diff : |Q - Qstar| ≤ Q / 6 := by
    rw [hdiff]
    let panelTerm (s m l : ℕ) : ℝ :=
      ((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) *
        expectAll r (fun tIdx ζ ω =>
          ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
            if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
              bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
                (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
                (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
                (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
            else 0)
    change |∑ s ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1 - s), ∑ l ∈ Finset.range (r + 1 - s), panelTerm s m l| ≤ Q / 6
    let B := (U_const r : ℝ) * (2 : ℝ) ^ (3 * r) *
      (2 * (A_const r : ℝ) * (D_const r : ℝ)) * Real.sqrt (p_rat r : ℝ) * Q
    have hB : 0 ≤ B := by unfold B; positivity
    have hz : ∀ s m l, m = 0 ∨ l = 0 → panelTerm s m l = 0 := by
      intro s m l hzero
      unfold panelTerm
      have hvan : ∀ (h : Fin s → V) (x : Fin m → V) (y : Fin l → V),
          has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) →
          bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y = 0 := by
        intro h x y hbad
        rcases hzero with hzero | hzero
        · subst m
          have hx : tupleSet x = ∅ := by simp [tupleSet]
          rw [hx, Finset.union_empty, Finset.union_eq_right.mpr Finset.subset_union_left] at hbad
          simp [bTuple, active _ hbad]
        · subst l
          have hy : tupleSet y = ∅ := by simp [tupleSet]
          rw [hy, Finset.union_empty, Finset.union_eq_left.mpr Finset.subset_union_left] at hbad
          simp [bTuple, active _ hbad]
      have hterm : ∀ (h : Fin s → V) (x : Fin m → V) (y : Fin l → V) (u v w : ℝ),
          (if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y * u * v * w
           else 0) = 0 := by
        intro h x y u v w
        split_ifs with hbad
        · rw [hvan h x y hbad]
          simp
        · rfl
      simp only [hterm, Finset.sum_const_zero, expectAll_const, mul_zero]
    have hb : ∀ s m l, s + m ≤ r → s + l ≤ r → |panelTerm s m l| ≤ B := by
      intro s m l hsm hsl
      exact panel_bound hq2 hr hsm hsl a active
    refine (bound_panels r panelTerm B hB hz hb).trans_eq ?_
    calc
      _ = ((C_const r : ℝ) * Real.sqrt (p_rat r : ℝ)) * Q / 3 := by
          unfold B C_const
          push_cast
          ring
      _ = Q / 6 := by rw [C_mul_sqrt_p hr]; ring
  exact habs_diff

theorem masked_comparison [Fact q.Prime] (hq2 : q ≠ 2)
    (V : Finset (Fin n → ZMod q)) {r : ℕ} (hr : 1 ≤ r)
    (a : Finset (Fin n → ZMod q) → ℝ) (active : ∀ I, has3AP I → a I = 0) :
    5 * rawForm V r a / 6 ≤ maskedForm V r a ∧
      maskedForm V r a ≤ 7 * rawForm V r a / 6 := by
  obtain ⟨h, h'⟩ := abs_le.mp (masked_error hq2 V hr a active)
  constructor <;> linarith

noncomputable def activePart [Fact q.Prime]
    (a : Finset (Fin n → ZMod q) → ℝ) (I : Finset (Fin n → ZMod q)) : ℝ := by
  classical
  exact if has3AP I then 0 else a I

theorem masked_projected [Fact q.Prime] (hq2 : q ≠ 2)
    (V : Finset (Fin n → ZMod q)) {r : ℕ} (hr : 1 ≤ r)
    (a : Finset (Fin n → ZMod q) → ℝ) :
    5 * rawForm V r (activePart a) / 6 ≤ maskedForm V r a ∧
      maskedForm V r a ≤ 7 * rawForm V r (activePart a) / 6 := by
  classical
  have hm : maskedForm V r a = maskedForm V r (activePart a) := by
    unfold maskedForm
    refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
    by_cases hI : has3AP I
    · have hIJ : has3AP (I ∪ J) := has3AP_mono Finset.subset_union_left hI
      simp [maskedMoment_zero_of_has3AP r hIJ]
    · by_cases hJ : has3AP J
      · have hIJ : has3AP (I ∪ J) := has3AP_mono Finset.subset_union_right hJ
        simp [maskedMoment_zero_of_has3AP r hIJ]
      · simp [activePart, hI, hJ]
  rw [hm]
  exact masked_comparison hq2 V hr (activePart a) (fun I hI => by simp [activePart, hI])

end UnconditionalLasserre

#print axioms UnconditionalLasserre.wing_count
#print axioms UnconditionalLasserre.masked_error
#print axioms UnconditionalLasserre.masked_comparison
#print axioms UnconditionalLasserre.masked_projected
