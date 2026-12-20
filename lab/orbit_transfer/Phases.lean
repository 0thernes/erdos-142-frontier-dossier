import Rigidity

/- The first two private helpers come from Defect142.Rigidity in the
   Frontier Dossier. Here the subgroup records phases of integer powers. -/
open Real
namespace Order142.Transfer
noncomputable section
private theorem generated {S : AddSubgroup ℝ} {a x : ℝ}
    (ha : IsLeast {g | g ∈ S ∧ 0 < g} a) (hx : x ∈ S) (hpos : 0 < x) :
    ∃ k : ℕ, k ≠ 0 ∧ x = (k : ℝ) * a := by
  have h : 0 < a := ha.1.2
  let k := ⌊x/a⌋₊
  have lo : (k : ℝ) * a ≤ x := (le_div_iff₀ h).mp (Nat.floor_le (by positivity))
  have hi : x < ((k : ℝ)+1)*a := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)
  have eq : x = (k : ℝ)*a := by
    refine le_antisymm ?_ lo
    by_contra! hl
    have hk := S.nsmul_mem ha.1.1 k
    rw [nsmul_eq_mul] at hk
    have bad : a ≤ x - (k : ℝ)*a := ha.2 ⟨S.sub_mem hx hk, sub_pos.mpr hl⟩
    linarith
  exact ⟨k, fun e => by rw [e, Nat.cast_zero, zero_mul] at eq; linarith, eq⟩

private theorem dense23 (S : AddSubgroup ℝ)
    (h2 : log 2 ∈ S) (h3 : log 3 ∈ S) : Dense (S : Set ℝ) := by
  have p2 : 0 < log 2 := log_pos (by norm_num)
  have p3 : 0 < log 3 := log_pos (by norm_num)
  refine S.dense_of_no_min ?_ ?_
  · intro he
    rw [he, AddSubgroup.mem_bot] at h2
    linarith
  · rintro ⟨a,ha⟩
    obtain ⟨i,_,ei⟩ := generated ha h2 p2
    obtain ⟨j,hj,ej⟩ := generated ha h3 p3
    have hlog : log ((2 : ℝ)^j) = log ((3 : ℝ)^i) := by
      rw [log_pow, log_pow, ei, ej]
      ring
    have eq : (2 : ℝ)^j = (3 : ℝ)^i := by
      simpa only [exp_log (by positivity : 0 < (2 : ℝ)^j),
        exp_log (by positivity : 0 < (3 : ℝ)^i)] using congrArg exp hlog
    have en : (2 : ℕ)^j = 3^i := by exact_mod_cast eq
    have dvd : (2 : ℕ) ∣ 3^i := en ▸ (dvd_pow_self 2 hj)
    exact (by decide : ¬(2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow dvd)

private def phases : AddSubgroup ℝ where
  carrier := {x | ∃ i j : ℤ, x = i * log 3 - j * log 2}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
    exact ⟨i+k,j+l,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨i,j,rfl⟩
    exact ⟨-i,-j,by push_cast; ring⟩

private theorem fromStep {a b x y : ℝ} (hb : 0 < b) (N : ℕ)
    (p q : ℕ) (hp : 0 < (p:ℝ)*a-q*b) (he : (p:ℝ)*a-q*b < y-x) :
    ∃ i j : ℕ, N ≤ i ∧ N ≤ j ∧ x < (i:ℝ)*a-j*b ∧ (i:ℝ)*a-j*b < y := by
  obtain ⟨m,hm⟩ := exists_nat_gt (((N:ℝ)*a-x)/b)
  have h := (div_lt_iff₀ hb).mp hm
  let D := (N:ℝ)*a - ((N:ℝ)+m)*b
  have hd : D < x := by unfold D; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hb.le]
  let r := (x-D)/((p:ℝ)*a-q*b)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hd.le) hp.le
  have hlo := (le_div_iff₀ hp).mp (Nat.floor_le hr)
  have hhi := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one r)
  let z := ⌊r⌋₊ + 1
  refine ⟨N+z*p, N+m+z*q, by omega, by omega, ?_⟩
  unfold z
  push_cast
  unfold D at hlo hhi
  constructor <;> linarith

/-- Both exponents can be required to exceed any fixed threshold. -/
theorem between {x y : ℝ} (h : x < y) (N : ℕ) :
    ∃ i j : ℕ, N ≤ i ∧ N ≤ j ∧ x < (i:ℝ)*log 3-j*log 2 ∧ (i:ℝ)*log 3-j*log 2 < y := by
  have p2 : 0 < log 2 := log_pos (by norm_num)
  have p3 : 0 < log 3 := log_pos (by norm_num)
  have hd := dense23 phases ⟨0,-1,by simp⟩ ⟨1,0,by simp⟩
  obtain ⟨r,hr,lo,hi⟩ := hd.exists_between
    (lt_min (sub_pos.mpr h) (lt_min p2 p3))
  obtain ⟨i,j,rfl⟩ := hr
  obtain ⟨e,e2,e3⟩ := lt_min_iff.mp hi |>.imp_right lt_min_iff.mp
  by_cases h0 : 0 ≤ i
  · have h1 : 0 ≤ j := by
      by_contra! h1
      have jj : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      have ii : (0:ℝ) ≤ i := by exact_mod_cast h0
      nlinarith
    apply fromStep p2 N i.toNat j.toNat
    · simpa only [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, ← Int.cast_natCast] using lo
    · simpa only [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, ← Int.cast_natCast] using e
  · have h1 : j ≤ 0 := by
      by_contra! h1
      have jj : (0:ℝ) < j := by exact_mod_cast h1
      have ii : (i:ℝ) < 0 := by exact_mod_cast (show i < 0 by omega)
      nlinarith
    have h2 : 0 ≤ -i := by omega
    have h3 : 0 ≤ -j := by omega
    have E : (((-j).toNat:ℕ):ℝ)*log 2-(-i).toNat*log 3 = i*log 3-j*log 2 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h3, ← Int.cast_natCast,
        Int.toNat_of_nonneg h2, Int.cast_neg, Int.cast_neg]
      ring
    obtain ⟨u,v,hu,hv,hl,hh⟩ := fromStep (x := -y) (y := -x)
      p3 N (-j).toNat (-i).toNat (by rw [E]; exact lo) (by rw [E]; linarith)
    exact ⟨v,u,hv,hu,by linarith,by linarith⟩

def chain (i : ℕ) : ℕ := 2 ^ (3 ^ i)

/-- Any dyadic tower can be approached from above by the cubing chain. -/
theorem sandwich (m : ℕ) (hm : 2 ≤ m) (s : ℕ) :
    ∃ i j : ℕ, s ≤ i ∧ s ≤ j ∧ m^(2^j) ≤ chain i ∧
      (chain i)^(2^s) ≤ (m^(2^j))^(2^s+1) := by
  have p2 : 0 < log 2 := log_pos (by norm_num)
  have ma : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have pm := log_pos ma
  let T : ℝ := 2^s
  have tp : 0 < T := by unfold T; positivity
  have ep := div_pos pm p2
  have hc : log (log m / log 2) < log (((T+1)*log m) / (T*log 2)) := by
    apply log_lt_log ep
    rw [div_lt_div_iff₀ p2 (by positivity)]
    nlinarith [mul_pos pm p2]
  obtain ⟨i,j,hi,hj,l,h⟩ := between hc s
  have e : exp ((i:ℝ)*log 3-j*log 2) = (3:ℝ)^i / 2^j := by
    rw [exp_sub, ← log_pow, ← log_pow, exp_log (by positivity), exp_log (by positivity)]
  have lo := exp_lt_exp.mpr l
  have up := exp_lt_exp.mpr h
  rw [exp_log ep,e,div_lt_div_iff₀ p2 (by positivity)] at lo
  rw [e,exp_log (by positivity),div_lt_div_iff₀ (by positivity) (by positivity)] at up
  have mp : 0 < (m:ℝ) := lt_trans zero_lt_one ma
  refine ⟨i,j,hi,hj,?_,?_⟩
  · have h1 : (m:ℝ)^(2^j:ℕ) ≤ (2:ℝ)^(3^i:ℕ) := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_pow]
      push_cast
      linarith
    unfold chain
    exact_mod_cast h1
  · have h2 : ((2:ℝ)^(3^i:ℕ))^(2^s:ℕ) ≤ ((m:ℝ)^(2^j:ℕ))^(2^s+1:ℕ) := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_pow,log_pow,log_pow]
      push_cast
      unfold T at up
      linarith
    unfold chain
    exact_mod_cast h2

#print axioms between
#print axioms sandwich
end
end Order142.Transfer