import WindowNet

/-! Aggregate the two inequalities in Mesh.Paid before trimming the last block. -/
noncomputable section
namespace ScaleGrowth
open WindowNet

def feasible (k X q : ℕ) (w : ℝ) : Prop :=
  ∃ a : ℕ, ((q:ℝ)-1)*k^2*(r k a : ℝ) ≤ w*q*r k X ∧
    ((q:ℝ)-1)*(k^2*(r k a : ℝ) + w*X) ≤ w*q*r k X + ((q:ℝ)-1)*k^2*a

lemma feasible_sum {k X q : ℕ} (hk : 0 < k) (hq : 2 ≤ q) :
    ClosedSum (feasible k X q) := by
  have pq : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have c : 0 ≤ ((q : ℝ)-1)*k^2 := mul_nonneg (by linarith) (sq_nonneg _)
  constructor
  · obtain ⟨f,_,eq⟩ := achieve hk 0
    have zr : r k 0 = 0 := by have := count_le f 0; omega
    exact ⟨0,by simp [zr],by simp [zr]⟩
  · rintro x y ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
    have sub : (r k (a+b) : ℝ) ≤ (r k a : ℝ)+r k b := by exact_mod_cast subadd hk a b
    have l := mul_le_mul_of_nonneg_left sub c
    refine ⟨a+b,by linarith only [ha,hb,l],?_⟩
    rw [Nat.cast_add a b]
    linarith only [ha',hb',l]

lemma prime_feasible {k X q p : ℕ} (hp : IsPrime p) (hq : 2 ≤ q)
    (h : q ≤ p) (hk : p ≤ k) : feasible k X q ((k : ℝ)^2/p) := by
  obtain ⟨a,h1,h2⟩ := budget hp hq h hk X
  have pp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hq' : ((q-1 : ℕ) : ℝ) = (q : ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have t1 : ((q : ℝ)-1)*p*r k a ≤ (q : ℝ)*r k X := by rw [← hq']; exact_mod_cast h1
  have t2 : ((q : ℝ)-1)*((p : ℝ)*r k a + X) ≤ (q : ℝ)*r k X + ((q : ℝ)-1)*p*a := by
    rw [← hq']; exact_mod_cast h2
  refine ⟨a,?_,?_⟩
  · apply le_of_mul_le_mul_left _ pp
    have e := div_mul_cancel₀ ((k:ℝ)^2) pp.ne'
    linarith only [mul_le_mul_of_nonneg_left t1 (sq_nonneg (k:ℝ)),
      congrArg (fun z : ℝ => z*q*r k X) e]
  · apply le_of_mul_le_mul_left _ pp
    have e := div_mul_cancel₀ ((k:ℝ)^2) pp.ne'
    linarith only [mul_le_mul_of_nonneg_left t2 (sq_nonneg (k:ℝ)),
      congrArg (fun z : ℝ => z*q*r k X) e, congrArg (fun z : ℝ => ((q:ℝ)-1)*z*X) e]

lemma cover_cost {k X N q : ℕ} {w : ℝ} (hk : 0 < k) (hq : 2 ≤ q)
    (h : feasible k X q w) (cover : (k : ℝ)^2*N ≤ w*X) :
    ((q:ℝ)-1)*k^2*(r k N : ℝ) ≤ w*q*r k X := by
  have pq : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have qm : 0 ≤ (q : ℝ)-1 := by linarith
  have c : 0 ≤ ((q : ℝ)-1)*k^2 := mul_nonneg qm (sq_nonneg _)
  obtain ⟨a,ha,ha'⟩ := h
  rcases le_total N a with le|le
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mono hk le)) c).trans ha
  · have sp : (r k N : ℝ)+a ≤ (r k a : ℝ)+N := by exact_mod_cast spare hk le
    linarith only [ha',mul_le_mul_of_nonneg_left sp c,mul_le_mul_of_nonneg_left cover qm]

set_option maxHeartbeats 1500000

lemma net_arithmetic {t K X N C q w R H : ℝ}
    (ht : 0 ≤ t) (hk : 0 < K) (_hx : 0 < X) (hn : 0 ≤ N)
    (hq : 2 ≤ q) (hr : 0 ≤ R) (hh : 0 ≤ H)
    (near : (2*t+1)*K ≤ (2*t+2)*(q-1)) (span : X ≤ C*N)
    (fine : 32*t*H*C ≤ K) (over : w*X ≤ K^2*N + 8*H*X) :
    t*K*X*(w*q*R) ≤ (q-1)*K^2*((t*K+t+1)*N*R) := by
  have h1 := mul_le_mul_of_nonneg_left span (show 0 ≤ 32*t*H by positivity)
  have h2 := mul_le_mul_of_nonneg_right fine hn
  have h3 := mul_le_mul_of_nonneg_left over ht
  have m : 4*t*w*X ≤ (4*t*K+1)*K*N := by linarith only [h1,h2,h3]
  have p : (4*t*K+1)*q ≤ 4*(t*K+t+1)*(q-1) := by
    by_cases b : q ≤ 2*K
    · linarith
    · linarith [mul_nonneg ht (show 0 ≤ q-1-K by linarith)]
  have hqpos : 0 < q := by linarith
  have l := mul_le_mul_of_nonneg_right m (show 0 ≤ q*K*R by positivity)
  have r := mul_le_mul_of_nonneg_right p (show 0 ≤ K^2*N*R by positivity)
  linarith only [l,r]

theorem net_comparison {S : Finset ℕ} {k q t C N X : ℕ} (hk : 0 < k) (hq : 2 ≤ q)
    (many : 2 ≤ S.card)
    (spec : ∀ p ∈ S, IsPrime p ∧ q ≤ p ∧ p ≤ k ∧ k ≤ 2*p)
    (near : (2*t+1)*k ≤ (2*t+2)*(q-1))
    (coarse : (16*(Real.log k / Real.log 2)+40*((k:ℝ)/S.card))*C ≤ k)
    (fine : 32*(t:ℝ)*((k:ℝ)/S.card)*C ≤ k)
    (hx : 0 < X) (span : X ≤ C*N) :
    (t*k)*X*r k N ≤ (t*k+t+1)*N*r k X := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  have span' : (X : ℝ) ≤ (C : ℝ)*N := by exact_mod_cast span
  have pq : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have pr : ∀ p ∈ S, (k : ℝ) ≤ 2*(p:ℝ) ∧ (p:ℝ) ≤ k ∧ feasible k X q ((k:ℝ)^2/p) := by
    intro p hp
    obtain ⟨prime,lo,up,b⟩ := spec p hp
    exact ⟨by exact_mod_cast b,by exact_mod_cast up,prime_feasible prime hq lo up⟩
  let M := 16*(Real.log k / Real.log 2)+40*((k:ℝ)/S.card)
  have M0 : 0 ≤ M := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    unfold M
    positivity
  have large : (k:ℝ)*M ≤ (k:ℝ)^2*N/X := by
    rw [le_div_iff₀ hx']
    change M*C ≤ (k:ℝ) at coarse
    have h1 := mul_le_mul_of_nonneg_left span' (mul_nonneg hk'.le M0)
    have h2 := mul_le_mul_of_nonneg_right coarse (show 0 ≤ (k:ℝ)*N by positivity)
    linarith only [h1,h2]
  obtain ⟨w,hw,lo,hi⟩ := reciprocal_net hk' (feasible_sum hk hq) many pr large
  have pay := cover_cost hk hq hw ((div_le_iff₀ hx').mp lo)
  have over : w*X ≤ (k:ℝ)^2*N + 8*((k:ℝ)/S.card)*X := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hx'] at hi
    linarith only [hi]
  have near' : (2*(t:ℝ)+1)*k ≤ (2*(t:ℝ)+2)*((q:ℝ)-1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ q by omega)]
    exact_mod_cast near
  have fin := net_arithmetic (Nat.cast_nonneg t) hk' hx' (Nat.cast_nonneg N) pq
    (Nat.cast_nonneg (r k X)) (by positivity) near' span' fine over
  have bound : ((t:ℝ)*k)*X*r k N ≤ ((t:ℝ)*k+t+1)*N*r k X := by
    apply le_of_mul_le_mul_left _ (show 0 < ((q:ℝ)-1)*k^2 by
      have : 0 < (q:ℝ)-1 := by linarith
      positivity)
    have c := mul_le_mul_of_nonneg_left pay (show 0 ≤ (t:ℝ)*k*X by positivity)
    linarith only [c,fin]
  exact_mod_cast bound

#print axioms net_comparison
end ScaleGrowth
