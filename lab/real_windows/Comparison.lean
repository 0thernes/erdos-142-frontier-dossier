import Chain

/-! The finite comparison and the grid furnished by a single prime interval. -/
open Filter Topology
noncomputable section
namespace ScaleGrowth.Wide
set_option maxHeartbeats 1600000

theorem comparison {k q N X : ℕ} {t C A B : ℝ} (hk : 0 < k)
    (hq : 2 ≤ q) (hqk : q ≤ k) (hx : 0 < X)
    (ht : 0 ≤ t) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (near : (2*t+1)*k ≤ (2*t+2)*(q-1:ℝ))
    (reserve : A*C ≤ k) (fine : 4*t*B*C ≤ 1)
    (g : Grid k q A B) (span : (X:ℝ) ≤ C*N) :
    t*k*X*r k N ≤ (t*k+t+1)*N*r k X := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have pq : (0:ℝ) < q-1 := by linarith
  have qk : (q:ℝ) ≤ k := by exact_mod_cast hqk
  have px := (Nat.cast_pos (α:=ℝ)).mpr hx
  have pn := Nat.cast_nonneg (α:=ℝ) N
  have reach : A ≤ (k:ℝ)*N/X := by
    apply (le_div_iff₀ px).mpr
    linarith [mul_le_mul_of_nonneg_left span ha, mul_le_mul_of_nonneg_right reserve pn]
  obtain ⟨L,c,lo,hi⟩ := g ((k:ℝ)*N/X+B) (by linarith)
  have cv : (k:ℝ)*N ≤ L*X := (div_le_iff₀ px).mp (by linarith)
  have ub : L*X ≤ (k:ℝ)*N+B*C*N := by
    have le : (L-B)*X ≤ (k:ℝ)*N := (le_div_iff₀ px).mp (by linarith)
    linarith [mul_le_mul_of_nonneg_left span hb]
  have coeff : t*q*((k:ℝ)+B*C) ≤ ((q:ℝ)-1)*(t*k+t+1) := by
    linarith [mul_le_mul_of_nonneg_left fine (Nat.cast_nonneg (α:=ℝ) q)]
  have cap : t*q*L*X ≤ ((q:ℝ)-1)*(t*k+t+1)*N := by
    linarith [mul_le_mul_of_nonneg_left ub (show 0 ≤ t*q by positivity),
      mul_le_mul_of_nonneg_right coeff pn]
  apply le_of_mul_le_mul_left _ pq
  linarith only [mul_le_mul_of_nonneg_left (coin_cost hk hq c cv) (show 0 ≤ t*X by positivity),
    mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) (r k X))]

/-- A prime interval with at least y / (2 log k) members yields a grid
with both reserve and k times the mesh bounded by M log k. -/
theorem interval_grid {k d y : ℕ} (hk : 0 < k)
    (low : (d+1)*y ≤ k) (high : k ≤ (d+2)*y) (hd : 2 ≤ d)
    {S : Finset ℕ}
    (spec : ∀ p ∈ S, IsPrime p ∧ d*y < p ∧ p ≤ (d+1)*y)
    (many : (y:ℝ)/2 < S.card*Real.log k) :
    let M : ℝ := 40+32*((d:ℝ)+2)
    Grid k (d*y+1) (M*Real.log k) (M*Real.log k/k) := by
  dsimp only
  have pk : (0:ℝ) < k := by positivity
  have card : 0 < S.card := by
    by_contra! bad
    rw [show S.card = 0 by omega, Nat.cast_zero, zero_mul] at many
    linarith [Nat.cast_nonneg (α:=ℝ) y]
  have ps : (0:ℝ) < S.card := by positivity
  have ne := Finset.card_pos.mp card
  have edge : k ≤ 2*(d*y) := by
    have h := Nat.mul_le_mul_right y hd
    grind only
  have primes : ∀ p ∈ S, IsPrime p ∧ d*y+1 ≤ p ∧ p ≤ k ∧ k ≤ 2*p := by
    intro p hp
    obtain ⟨pr,l,u⟩ := spec p hp
    exact ⟨pr,l,u.trans low,by omega⟩
  have diam : ∀ i ∈ S, ∀ j ∈ S, 2*(i-j) ≤ k := by
    intro i hi j hj
    have a := (primes i hi).2.2.1
    have b := (primes j hj).2.2.2
    omega
  obtain ⟨p,hp⟩ := ne
  obtain ⟨pr,lp,up,h⟩ := primes p hp
  have pp := (Nat.cast_pos (α:=ℝ)).mpr (show 0 < p by omega)
  have first : Grid k (d*y+1) 0 (4*k/k) := by
    refine (start (.unit pr lp up) (by positivity)).weaken le_rfl ?_
    rw [mul_div_cancel_right₀ _ pk.ne', div_le_iff₀ pp]
    have kl : (k:ℝ) ≤ 2*p := by exact_mod_cast h
    linarith
  have l := Real.log_nonneg ((Nat.one_le_cast (α:=ℝ)).mpr hk)
  have top : (k:ℝ) ≤ ((d:ℝ)+2)*y := by exact_mod_cast high
  have share : (k:ℝ)/S.card ≤ 2*((d:ℝ)+2)*Real.log k := by
    apply (div_le_iff₀ ps).mpr
    linarith [mul_le_mul_of_nonneg_left many.le (show (0:ℝ) ≤ d+2 by positivity)]
  refine (grid_of_primes hk hk (Finset.card_pos.mp card) primes diam first).weaken ?_ ?_
  · rw [mul_div_assoc]
    linarith
  · apply div_le_div_of_nonneg_right _ pk.le
    rw [mul_div_assoc]
    linarith [div_nonneg pk.le ps.le]

#print axioms comparison
#print axioms interval_grid
end ScaleGrowth.Wide
