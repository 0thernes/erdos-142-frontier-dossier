import Coins

open Filter Topology
noncomputable section
namespace ScaleGrowth.Wide
set_option maxHeartbeats 1600000

theorem Grid.weaken {k q : ℕ} {A B A' B' : ℝ} (g : Grid k q A B)
    (ha : A ≤ A') (hb : B ≤ B') : Grid k q A' B' := by
  intro T ht
  obtain ⟨L,hL,lo,hi⟩ := g T (ha.trans ht)
  exact ⟨L,hL,lo,hi.trans (add_le_add_right hb _)⟩

/-- Keep at least half the points in half the diameter. -/
theorem halve {S : Finset ℕ} {p r : ℕ} (bounds : ∀ i ∈ S, r ≤ i ∧ i ≤ p) :
    ∃ U ⊆ S, S.card ≤ 2*U.card ∧ ∀ i ∈ U, ∀ j ∈ U, 2*(i-j) ≤ p-r := by
  let test := fun i => 2*i ≤ p+r
  let L := S.filter test
  let R := S.filter fun i => ¬ test i
  have sum : L.card+R.card = S.card := Finset.card_filter_add_card_filter_not test
  by_cases h : S.card ≤ 2*L.card
  · refine ⟨L,Finset.filter_subset _ _, h, ?_⟩
    intro i hi j hj
    obtain ⟨_,a⟩ := Finset.mem_filter.mp hi
    obtain ⟨b,_⟩ := bounds j (Finset.mem_filter.mp hj).1
    unfold test at a
    omega
  · refine ⟨R,Finset.filter_subset _ _, by omega, ?_⟩
    intro i hi j hj
    obtain ⟨_,a⟩ := Finset.mem_filter.mp hj
    obtain ⟨_,b⟩ := bounds i (Finset.mem_filter.mp hi).1
    unfold test at a
    omega

theorem charge {A H D s u v : ℝ} (hd : 1 ≤ D) (hh : 2*D ≤ H)
    (hs : 0 < s) (hl : s ≤ 2*D) (hu : s ≤ 2*u) (hv : v ≤ 8*H/D + 2) :
    A+v+40*Real.log D+16*D/u ≤ A+40*Real.log H+16*H/s := by
  have pd : 0 < D := by linarith
  have pu : 0 < u := by linarith
  have hs' : 16*D/u ≤ 32*D/s := by
    rw [div_le_div_iff₀ pu hs]
    linarith [mul_le_mul_of_nonneg_left hu pd.le]
  have log2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  have logH := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by norm_num) pd.ne'] at logH
  have lin : 8*H/D + 32*D/s ≤ 16*H/s + 16 := by
    field_simp
    linarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)]
  linarith

theorem refine_grid {k q p r H : ℕ} {A : ℝ} (hk : 0 < k)
    (hpr : r < p) (lo : k ≤ 2*r) (hi : p ≤ k)
    (cp : Coin k q ((k:ℝ)/p)) (cr : Coin k q ((k:ℝ)/r))
    (g : Grid k q A (4*H/k)) :
    ∃ v : ℝ, v ≤ 8*H/((p-r:ℕ):ℝ)+2 ∧ Grid k q (A+v) (4*((p-r:ℕ):ℝ)/k) := by
  let D := ((p-r:ℕ):ℝ)
  let a := (k:ℝ)/p
  let E := (k:ℝ)/r-a
  have pd : 0 < D := Nat.cast_pos.mpr (by omega)
  have pk : (0:ℝ) < k := by positivity
  have pr : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr (by omega)
  have dd : D = (p:ℝ)-r := Nat.cast_sub hpr.le
  have rp : (r:ℝ) ≤ p := by exact_mod_cast hpr.le
  have kl : (k:ℝ) ≤ 2*r := by exact_mod_cast lo
  have kp : (p:ℝ) ≤ k := by exact_mod_cast hi
  have eq : E = k*D/((p:ℝ)*r) := by
    unfold E a
    rw [dd]
    field_simp
  have lower : D/k ≤ E := by
    rw [eq, div_le_div_iff₀ pk (by positivity)]
    have h := mul_le_mul kp (rp.trans kp) pr.le pk.le
    linarith [mul_le_mul_of_nonneg_left h pd.le]
  have upper : E ≤ 4*D/k := by
    rw [eq, div_le_div_iff₀ (by positivity) pk]
    have h := mul_le_mul (show (k:ℝ) ≤ 2*p by linarith) kl pk.le (by positivity)
    linarith [mul_le_mul_of_nonneg_left h pd.le]
  have ep : 0 < E := lt_of_lt_of_le (by positivity) lower
  let J := ⌈4*(H:ℝ)/D⌉₊
  have jge : 4*(H:ℝ)/D ≤ J := Nat.le_ceil _
  have jlt : (J:ℝ) < 4*(H:ℝ)/D + 1 := Nat.ceil_lt_add_one (by positivity)
  have budget : 4*(H:ℝ)/k ≤ J*E := calc
    _ = (4*(H:ℝ)/D)*(D/k) := by field_simp
    _ ≤ _ := mul_le_mul jge lower (by positivity) (by positivity)
  have ca : Coin k q (a+E) := by simpa [E] using cr
  refine ⟨J*a, ?_, (exchange g cp ca ep budget).weaken le_rfl upper⟩
  have cap : a ≤ 2 := (div_le_iff₀ pp).mpr (by linarith)
  change (J:ℝ)*a ≤ 8*(H:ℝ)/D+2
  rw [show 8*(H:ℝ)/D = 2*(4*(H:ℝ)/D) by ring]
  linarith [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) J)]

/-- Successive endpoint exchanges telescope. The active interval has
diameter at most H/2. Replacing H by the actual diameter of its prime
set keeps the reserve proportional to log H + H / card. -/
theorem grid_of_primes {k q : ℕ} (hk : 0 < k) {H : ℕ} (hH : 0 < H)
    {S : Finset ℕ} (ne : S.Nonempty)
    (spec : ∀ p ∈ S, IsPrime p ∧ q ≤ p ∧ p ≤ k ∧ k ≤ 2*p)
    (diam : ∀ i ∈ S, ∀ j ∈ S, 2*(i-j) ≤ H) {A : ℝ}
    (g : Grid k q A (4*H/k)) :
    Grid k q (A+40*Real.log H+16*H/S.card) (4*H/S.card/k) := by
  induction H using Nat.strong_induction_on generalizing A S with
  | h H ih =>
    let p := S.max' ne
    let r := S.min' ne
    have mp : p ∈ S := S.max'_mem ne
    have mr : r ∈ S := S.min'_mem ne
    have bounds : ∀ i ∈ S, r ≤ i ∧ i ≤ p :=
      fun i hi => ⟨S.min'_le i hi, S.le_max' i hi⟩
    have hc : 0 < S.card := Finset.card_pos.mpr ne
    have size : S.card ≤ p-r+1 := by
      have inc : S ⊆ Finset.Icc r p := fun i hi => Finset.mem_Icc.mpr (bounds i hi)
      have a := Finset.card_le_card inc
      rw [Nat.card_Icc] at a
      omega
    by_cases h : r < p
    · have hd := diam p mp r mr
      obtain ⟨hp,hqp,hpk,_⟩ := spec p mp
      obtain ⟨hr,hqr,hrk,hkr⟩ := spec r mr
      obtain ⟨v,cost,g'⟩ := refine_grid hk h hkr hpk (.unit hp hqp hpk) (.unit hr hqr hrk) g
      obtain ⟨U,sub,half,b⟩ := halve bounds
      have pos : 0 < U.card := by omega
      have step := ih (p-r) (by omega) (by omega) (Finset.card_pos.mp pos)
        (fun i hi => spec i (sub hi)) b g'
      have c : (0:ℝ) < S.card := by positivity
      have c' : (0:ℝ) < U.card := by positivity
      have hs : (S.card:ℝ) ≤ 2*U.card := by exact_mod_cast half
      have hh : (2:ℝ)*((p-r:ℕ):ℝ) ≤ H := by exact_mod_cast hd
      apply step.weaken
      · exact charge (by exact_mod_cast (show 1 ≤ p-r by omega)) hh c
          (by exact_mod_cast (show S.card ≤ 2*(p-r) by omega)) hs cost
      · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
        rw [div_le_div_iff₀ c' c]
        linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (p-r)),
          mul_le_mul_of_nonneg_right hh c'.le]
    · have card : S.card = 1 := by omega
      rw [card, Nat.cast_one, div_one, div_one]
      refine g.weaken ?_ le_rfl
      have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hH)
      linarith [Nat.cast_nonneg (α:=ℝ) H]

#print axioms grid_of_primes
end ScaleGrowth.Wide
