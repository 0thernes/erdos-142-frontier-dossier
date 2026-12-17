import Seed
import ExactLimit

/-! A finite prescription and the optimal lower limit with eventual gaps. -/
namespace Seed
open ShortBlocks ScaleGrowth Filter
set_option maxHeartbeats 3000000

theorem grows {k : ℕ} (hk : 5 ≤ k) (m : ℕ) :
    ∃ M, ∀ N ≥ M, m ≤ r k N := by
  have g := free hk (n:=6) (by decide) (by omega)
  have z := infinite hk (n:=6) (by decide) m
  refine ⟨width 6 (2^m), fun N hN => ?_⟩
  have a := cap (by omega) (width 6 (2^m)) g
  have b := mono (k:=k) (by omega) hN
  omega

theorem upper_one {k : ℕ} (hk : 5 ≤ k) {g : ℕ → Bool} (hg : Free k g) :
    ∀ᶠ i in atTop, fraction k g i ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
  have pos : (0:ℝ) < r k i := by exact_mod_cast (positive (k:=k) (by omega) hi)
  unfold fraction
  exact (div_le_one pos).mpr (by exact_mod_cast cap (by omega) i hg)

/-- Even a one-sided, asymptotically negligible count advantage is harmless. -/
theorem compare {k : ℕ} (hk : 5 ≤ k) {f g : ℕ → Bool} (hg : Free k g)
    (small : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N in atTop, (count f N : ℝ) ≤ count g N + ε * r k N) :
    liminf (fraction k f) atTop ≤ liminf (fraction k g) atTop := by
  by_contra! e
  obtain ⟨a,ha,hb⟩ := exists_between e
  obtain ⟨b,hb1,hb2⟩ := exists_between hb
  have lo : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fraction k f) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun i => by
      change 0 ≤ fraction k f i
      unfold fraction
      positivity)⟩
  apply (not_le_of_gt ha)
  refine le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop (upper_one hk hg)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_lt_of_lt_liminf hb2 lo,
    small (b-a) (sub_pos.mpr hb1)] with i hi hf hv
  have pos : (0:ℝ) < r k i := by exact_mod_cast (positive (k:=k) (by omega) hi)
  unfold fraction at hf ⊢
  apply (le_div_iff₀ pos).mpr
  have t := (lt_div_iff₀ pos).mp hf
  linarith only [t,hv]

theorem same_limit {k L : ℕ} (hk : 5 ≤ k) {f g : ℕ → Bool}
    (hf : Free k f) (hg : Free k g) (same : ∀ x, L ≤ x → f x = g x) :
    liminf (fraction k f) atTop = liminf (fraction k g) atTop := by
  have side {u v : ℕ → Bool} (hv : Free k v) (eq : ∀ x, L ≤ x → u x = v x) :
      liminf (fraction k u) atTop ≤ liminf (fraction k v) atTop := by
    apply compare hk hv
    intro ε hε
    obtain ⟨m,hm⟩ := exists_nat_gt ((L : ℝ)/ε)
    obtain ⟨M,hM⟩ := grows hk m
    filter_upwards [eventually_ge_atTop L, eventually_ge_atTop M] with N hN hN'
    have a := offset eq hN
    have c := count_le u L
    have d : (count u N : ℝ) ≤ count v N + (L : ℝ) := by
      exact_mod_cast (show count u N ≤ count v N + L by omega)
    have b : (m : ℝ) ≤ r k N := by exact_mod_cast hM N hN'
    have i := (div_lt_iff₀ hε).mp hm
    have j := mul_le_mul_of_nonneg_left b hε.le
    linarith only [i,j,d]
  exact le_antisymm (side hg same) (side hf fun x h => (same x h).symm)

theorem late_upper {k n H : ℕ} (hk : 5 ≤ k) (hn : 3 ≤ n) (hu : n ≤ 6)
    (hc : 2*(n+2) ≤ (k-1)*(n-2)) {f : ℕ → Bool} (hf : Free k f)
    (hg : LateGaps n H f) : liminf (fraction k f) atTop ≤ 2/(n:ℝ) := by
  let g := fun x : ℕ => if x < 2*H then false else f x
  have eq (x : ℕ) (h : 2*H ≤ x) : f x = g x := by
    simp only [g, ite_eq_right (show ¬x < 2*H by omega)]
  have hgf : Free k g := by
    intro a d hd hit
    apply hf a d hd
    intro i hi
    have e := hit _ hi
    unfold g at e
    split at e
    · contradiction
    · exact e
  rw [same_limit hk hf hgf eq]
  apply upper_liminf hk hn hu hc hgf
  intro j x lo hi
  unfold g
  split
  · rfl
  · have h := (geom (w:=2^j) hn).2.1
    exact hg j x (by omega) lo hi

def Unbounded (f : ℕ → Bool) : Prop := ∀ m : ℕ, ∃ N, m ≤ count f N

theorem prescribe {k n H : ℕ} (hk : 5 ≤ k) (hn : 3 ≤ n) (hu : n ≤ 6)
    (hc : 2*(n+2) ≤ (k-1)*(n-2)) {s : ℕ → Bool} (hs : Admissible k H s)
    (hH : n+2 ≤ 2*H) :
    ∃ f : ℕ → Bool, Free k f ∧ Unbounded f ∧ (∀ i < H, f i = s i) ∧
      LateGaps n H f ∧ liminf (fraction k f) atTop = 2/(n:ℝ) := by
  let p := pick k n
  let f := join H s p
  have hp : Free k p := free hk hn hc
  have same : ∀ x, 2*H ≤ x → f x = p x := after H s p
  have hf : Free k f := join_free hk hn hc hs hp (same_pick hn) hH
  refine ⟨f,hf,?_,fun i h => ite_eq_left h,Seed.late (same_pick hn),?_⟩
  · intro m
    let N := width n (2^(m+2*H))
    have e : m+2*H+4 ≤ count p N := infinite hk hn (m+2*H)
    have a := count_le p N
    have b := count_le p (2*H)
    have c := offset same (show 2*H ≤ N by omega)
    exact ⟨N,by omega⟩
  · exact (same_limit hk hf hp same).trans (sharp_liminf hk hn hu hc)

/-- Optimal at the two early prefixes AND optimal among eventual-gap competitors. -/
theorem joint {k t n : ℕ} (ht : 1 ≤ t) (eq : k = 6*t+3) (hn : 3 ≤ n) (hu : n ≤ 6)
    (hc : 2*(n+2) ≤ (k-1)*(n-2)) :
    ∃ f : ℕ → Bool, Free k f ∧ Unbounded f ∧ count f (2*k-1) = r k (2*k-1) ∧
      count f (3*k-1) + 1 = r k (3*k-1) ∧ LateGaps n (3*k-1) f ∧
      liminf (fraction k f) atTop = 2/(n:ℝ) := by
  obtain ⟨s,hs,a,b⟩ := obstruction_attained ht eq
  have ok : Admissible k (3*k-1) s := fun u d hd _ hit => hs u d hd hit
  obtain ⟨f,hf,unb,agree,gaps,lim⟩ := prescribe (by omega) hn hu hc ok (by omega)
  obtain ⟨r₁,r₂⟩ := obstruction_values ht eq
  have u : count f (2*k-1) = count s (2*k-1) := counts (fun x h => agree x (by omega))
  have v : count f (3*k-1) = count s (3*k-1) := counts agree
  exact ⟨f,hf,unb,by omega,by omega,gaps,lim⟩

end Seed
#print axioms Seed.compare
#print axioms Seed.same_limit
#print axioms Seed.late_upper
#print axioms Seed.prescribe
#print axioms Seed.joint
