import Limits
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
A finite approximation lemma. The units are k² times the usual reciprocal
weights. Repeatedly restrict to the more populous half of a set of integers.
-/
noncomputable section
namespace ScaleGrowth.WindowNet

structure ClosedSum (A : ℝ → Prop) : Prop where
  empty : A 0
  join : ∀ {x y}, A x → A y → A (x + y)

variable {A : ℝ → Prop}

lemma ClosedSum.copies (ha : ClosedSum A) {a : ℝ} (h : A a) (m : ℕ) :
    A (m * a) := by
  induction m with
  | zero => simpa using ha.empty
  | succ n ih => simpa [add_mul] using ha.join ih h

/-- Every point from B to B+R admits an approximation from below, of error ≤ E. -/
def Net (A : ℝ → Prop) (B R E : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ R → ∃ w, A w ∧ w ≤ B+x ∧ B+x ≤ w+E

lemma residue {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    0 ≤ x - ⌊x/a⌋₊ * a ∧ x - ⌊x/a⌋₊ * a ≤ a := by
  have h := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hx ha.le))
  have h' := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (x/a))
  constructor <;> linarith

lemma stretch (ha : ClosedSum A) {B R E a b T : ℝ} (net : Net A B R E)
    (pa : A a) (pb : A b) (dg : 0 < b-a) (small : b-a ≤ R) (ht : 0 ≤ T) :
    ∃ m : ℕ, (m : ℝ) * (b-a) ≤ T ∧ Net A (B+m*a) T E := by
  let m := ⌊T/(b-a)⌋₊
  refine ⟨m, (le_div_iff₀ dg).mp (Nat.floor_le (div_nonneg ht dg.le)), ?_⟩
  intro x hx xt
  let j := ⌊x/(b-a)⌋₊
  have jm : j ≤ m := Nat.floor_mono (div_le_div_of_nonneg_right xt dg.le)
  have r := residue hx dg
  obtain ⟨w,hw,lo,hi⟩ := net _ r.1 (r.2.trans small)
  have e : ((m-j : ℕ) : ℝ) = (m : ℝ) - j := Nat.cast_sub jm
  refine ⟨w+((m-j : ℕ) : ℝ)*a+j*b,ha.join (ha.join hw (ha.copies pa _)) (ha.copies pb _), ?_⟩
  rw [e]
  change w ≤ B+(x-j*(b-a)) at lo
  change B+(x-j*(b-a)) ≤ w+E at hi
  constructor <;> linarith

lemma finish (ha : ClosedSum A) {B R E a z : ℝ} (net : Net A B R E)
    (pa : A a) (ap : 0 < a) (small : a ≤ R) (large : B ≤ z) :
    ∃ w, A w ∧ w ≤ z ∧ z ≤ w+E := by
  have r := residue (sub_nonneg.mpr large) ap
  obtain ⟨w,hw,lo,hi⟩ := net _ r.1 (r.2.trans small)
  refine ⟨w+⌊(z-B)/a⌋₊*a,ha.join hw (ha.copies pa _), ?_⟩
  constructor <;> linarith

structure Ends (S : Finset ℕ) (u v : ℕ) : Prop where
  left : u ∈ S
  right : v ∈ S
  bounds : ∀ p ∈ S, u ≤ p ∧ p ≤ v

lemma ends_exist {S : Finset ℕ} (h : 2 ≤ S.card) : ∃ u v, Ends S u v := by
  have he : S.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨_,_,S.min'_mem he,S.max'_mem he,fun p hp => ⟨S.min'_le p hp,S.le_max' p hp⟩⟩

lemma Ends.width {S : Finset ℕ} {u v : ℕ} (h : Ends S u v) (hs : 2 ≤ S.card) :
    1 ≤ (v : ℝ)-u ∧ (S.card : ℝ) ≤ 2*((v : ℝ)-u) := by
  have sub : S ⊆ Finset.Icc u v := fun p hp => Finset.mem_Icc.mpr (h.bounds p hp)
  have hc := Finset.card_le_card sub
  rw [Nat.card_Icc] at hc
  have h1 : (u : ℝ) + 1 ≤ v := by exact_mod_cast (show u+1 ≤ v by omega)
  have h2 : (S.card : ℝ) + u ≤ (v : ℝ) + 1 := by exact_mod_cast (show S.card+u ≤ v+1 by omega)
  constructor <;> linarith

lemma split_half {S : Finset ℕ} {u v : ℕ} (h : Ends S u v) (hs : 2 < S.card) :
    ∃ T : Finset ℕ, T ⊆ S ∧ 2 ≤ T.card ∧ T.card < S.card ∧ S.card ≤ 2*T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, 2*j+u ≤ v+2*i := by
  let P := fun i : ℕ => 2*i ≤ u+v
  let L := S.filter P
  let R := S.filter (fun i => ¬P i)
  have hu : u ≤ v := (h.bounds v h.right).1
  have uv : u < v := by
    have t := (h.width (by omega)).1
    exact_mod_cast (show (u : ℝ) < (v : ℝ) by linarith)
  have l : 0 < L.card := Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨h.left,by unfold P; omega⟩⟩
  have r : 0 < R.card := Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨h.right,by unfold P; omega⟩⟩
  have c : L.card + R.card = S.card := Finset.card_filter_add_card_filter_not P
  by_cases b : R.card ≤ L.card
  · refine ⟨L, Finset.filter_subset _ _, by omega, by omega, by omega, ?_⟩
    intro i hi j hj
    have hi' := (h.bounds i (Finset.mem_filter.mp hi).1).1
    have hj' := (Finset.mem_filter.mp hj).2
    unfold P at hj'
    omega
  · refine ⟨R, Finset.filter_subset _ _, by omega, by omega, by omega, ?_⟩
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (h.bounds j (Finset.mem_filter.mp hj).1).2
    unfold P at hi'
    omega

def cost (D n : ℝ) := 16 * (Real.log D / Real.log 2) + 32 * (D/n)

lemma step_cost {D d n s m : ℝ} (hd : 1 ≤ d) (hn : 0 < n) (hs : 0 < s)
    (half : 2*d ≤ D) (many : n ≤ 2*s) (width : s ≤ 2*d) (slots : m*d ≤ 4*D) :
    d/s ≤ D/n ∧ cost d s + 2*m ≤ cost D n := by
  have dg : 0 < d := by linarith
  have big : 0 < D := by linarith
  have t1 : D ≤ 2*(D/n)*s := by
    have h := mul_le_mul_of_nonneg_left many (div_nonneg big.le hn.le)
    rw [div_mul_cancel₀ _ hn.ne'] at h
    linarith
  have eq := div_mul_cancel₀ d hs.ne'
  have mono : d/s ≤ D/n := by
    apply le_of_mul_le_mul_right _ hs
    linarith
  have t2 := mul_le_mul_of_nonneg_left width (sub_nonneg.mpr mono)
  have t3 : 2*m ≤ 16+32*(D/n-d/s) := by
    apply le_of_mul_le_mul_right _ dg
    linarith
  have lg := Real.log_le_log (by positivity) half
  rw [Real.log_mul (by norm_num) dg.ne'] at lg
  have log2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have gain : 1+Real.log d/Real.log 2 ≤ Real.log D/Real.log 2 := by
    rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ log2]
    linarith
  refine ⟨mono, ?_⟩
  unfold cost
  linarith

lemma gap {k u v : ℝ} (hk : 0 < k) (hu : k ≤ 2*u) (hv : v ≤ k) (lt : u < v) :
    0 < k^2/v ∧ k^2/v ≤ 2*k ∧
      v-u ≤ k^2/u-k^2/v ∧ k^2/u-k^2/v ≤ 4*(v-u) := by
  have up : 0 < u := by linarith
  have vp := up.trans lt
  have low : u*v ≤ k^2 := by rw [sq]; exact mul_le_mul (lt.le.trans hv) hv vp.le hk.le
  have high : k^2 ≤ 4*(u*v) := by
    have := mul_le_mul hu (show k ≤ 2*v by linarith) hk.le (by positivity)
    linarith
  have e : k^2/u-k^2/v = (v-u)*k^2/(u*v) := by field_simp
  rw [e]
  refine ⟨by positivity, (div_le_iff₀ vp).mpr ?_, (le_div_iff₀ (by positivity)).mpr ?_,
    (div_le_iff₀ (by positivity)).mpr ?_⟩
  · nlinarith
  · exact mul_le_mul_of_nonneg_left low (sub_nonneg.mpr lt.le)
  · linarith only [mul_le_mul_of_nonneg_left high (sub_nonneg.mpr lt.le)]


set_option maxHeartbeats 1000000

lemma recursive_net {K : ℝ} (hK : 0 < K) (ha : ClosedSum A)
    (n : ℕ) (S : Finset ℕ) (size : S.card = n) (many : 2 ≤ S.card)
    (spec : ∀ p ∈ S, K ≤ 2*(p : ℝ) ∧ (p : ℝ) ≤ K ∧ A (K^2/p))
    (u v : ℕ) (h : Ends S u v) :
    ∃ B, B ≤ K * cost ((v : ℝ)-u) S.card ∧
      Net A B (4*((v : ℝ)-u)) (8*(((v : ℝ)-u)/S.card)) := by
  induction n using Nat.strong_induction_on generalizing S u v with
  | h n ih =>
    have hd := (h.width many).1
    by_cases hn : S.card = 2
    · refine ⟨0, mul_nonneg hK.le ?_, ?_⟩
      · have := Real.log_nonneg hd
        have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
        have : 0 < (v : ℝ)-u := by linarith
        unfold cost
        positivity
      · intro x hx hxr
        refine ⟨0,ha.empty,by linarith,?_⟩
        rw [hn]
        push_cast
        linarith
    obtain ⟨T,sub,nt,ss,den,dia⟩ := split_half h (by omega)
    obtain ⟨i,j,ij⟩ := ends_exist nt
    obtain ⟨B,hB,g⟩ := ih T.card (by omega) T rfl nt (fun p hp => spec p (sub hp)) i j ij
    obtain ⟨hi,_,pi⟩ := spec i (sub ij.left)
    obtain ⟨_,hj,pj⟩ := spec j (sub ij.right)
    obtain ⟨one,wd⟩ := ij.width nt
    obtain ⟨_,a2,lb,ub⟩ := gap hK hi hj (by linarith)
    obtain ⟨m,hm,net⟩ := stretch ha g pj pi (by linarith) ub
      (show 0 ≤ 4*((v : ℝ)-u) by linarith)
    have half : 2*((j : ℝ)-i) ≤ (v : ℝ)-u := by
      have dh : 2*(j : ℝ)+u ≤ (v : ℝ)+2*i := by exact_mod_cast dia i ij.left j ij.right
      linarith
    have pn : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
    have pt : (0 : ℝ) < T.card := Nat.cast_pos.mpr (by omega)
    have slots := (mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg m)).trans hm
    obtain ⟨er,cs⟩ := step_cost one pn pt half (by exact_mod_cast den) wd slots
    refine ⟨B+m*(K^2/j), ?_, ?_⟩
    · have ac := mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg m)
      have cc := mul_le_mul_of_nonneg_left cs hK.le
      linarith only [cc,hB,ac]
    · intro x hx hx'
      obtain ⟨w,pw,le,le'⟩ := net x hx hx'
      exact ⟨w,pw,le,by linarith only [le',er]⟩


/-- A finite grid from a set of distinct integers in [K/2,K].
The starting point and the overshoot depend only on K and the cardinality. -/
theorem reciprocal_net {K : ℝ} (hK : 0 < K) (ha : ClosedSum A)
    {S : Finset ℕ} (many : 2 ≤ S.card)
    (spec : ∀ p ∈ S, K ≤ 2*(p : ℝ) ∧ (p : ℝ) ≤ K ∧ A (K^2/p))
    {z : ℝ} (large : K * (16 * (Real.log K / Real.log 2) + 40 * (K/S.card)) ≤ z) :
    ∃ w, A w ∧ z ≤ w ∧ w ≤ z+8*(K/S.card) := by
  obtain ⟨u,v,h⟩ := ends_exist many
  obtain ⟨B,hB,g⟩ := recursive_net hK ha S.card S rfl many spec u v h
  obtain ⟨hu,_,pu⟩ := spec u h.left
  obtain ⟨_,hv,pv⟩ := spec v h.right
  obtain ⟨one,wd⟩ := h.width many
  obtain ⟨ap,a2,lb,ub⟩ := gap hK hu hv (by linarith)
  obtain ⟨m,hm,net⟩ := stretch ha g pv pu (by linarith) ub (show 0 ≤ 2*K by positivity)
  have pn : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
  have top : (v : ℝ)-u ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) u]
  have log2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have lg := div_le_div_of_nonneg_right (Real.log_le_log (by linarith) top) log2.le
  have er := div_le_div_of_nonneg_right top pn.le
  have mn : 2*(m : ℝ) ≤ 8*(K/S.card) := by
    apply le_of_mul_le_mul_right _ pn
    have s1 := (mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg m)).trans hm
    have s2 := mul_le_mul_of_nonneg_left wd (Nat.cast_nonneg m)
    linarith only [s1,s2,div_mul_cancel₀ K pn.ne']
  have l : B+m*(K^2/v) ≤ z := by
    have cc : cost ((v : ℝ)-u) S.card + 2*m ≤ 16*(Real.log K / Real.log 2)+40*(K/S.card) := by
      unfold cost
      linarith only [lg,er,mn]
    have ac := mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg m)
    linarith only [hB, ac, (mul_le_mul_of_nonneg_left cc hK.le).trans large]
  obtain ⟨w,hw,lo,hi⟩ := finish ha net pv ap a2
    (l.trans (le_add_of_nonneg_right (show 0 ≤ 8*(K/S.card) by positivity)))
  exact ⟨w,hw,by linarith only [hi, er],lo⟩

#print axioms reciprocal_net
end ScaleGrowth.WindowNet
