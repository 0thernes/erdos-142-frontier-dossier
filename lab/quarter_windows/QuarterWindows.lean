import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common prefix cuts for separated blocks
Alexander Stephen Donahue, Independent Researcher, Spokane, Washington.
ORCID 0009-0006-8168-9648.

The finite interval optimum is identified with Mathlib's rothNumberNat.
See Splice.quarter_windows and Splice.variable_blocks_liminf.
-/

section
/-! The interval extremal function and the persistent adjacent gap. -/
namespace Splice
noncomputable section

def Free (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → (∀ i : ℕ, i < k → a + i*d ∈ s) → False

private theorem has_optimum {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ s : Finset ℕ, s ⊆ Finset.range N ∧ Free k s ∧
      ∀ t : Finset ℕ, t ⊆ Finset.range N → Free k t → t.card ≤ s.card := by
  classical
  let family := (Finset.range N).powerset.filter (Free k)
  have h : family.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro a d _ h
    exact Finset.notMem_empty _ (h 0 hk)
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image family Finset.card h
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_filter.mp hs
  refine ⟨s, Finset.mem_powerset.mp hs₁, hs₂, ?_⟩
  intro t ht ft
  exact hmax t (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,ft⟩)

/-- The maximum cardinality in the interval from 0 through N−1. -/
def r (k N : ℕ) : ℕ :=
  if hk : 0 < k then (Classical.choose (has_optimum hk N)).card else 0

theorem extremizer {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ s : Finset ℕ, s ⊆ Finset.range N ∧ Free k s ∧ s.card = r k N := by
  have h := Classical.choose_spec (has_optimum hk N)
  exact ⟨_, h.1, h.2.1, by rw [r, dite_eq_left hk]⟩

theorem card_le {k N : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range N) (hf : Free k s) :
    s.card ≤ r k N := by
  have hk : 0 < k := by
    by_contra! h
    exact hf 0 1 (by decide) (fun i hi => False.elim (by omega))
  rw [r, dite_eq_left hk]
  exact (Classical.choose_spec (has_optimum hk N)).2.2 s hs hf

theorem mono {k : ℕ} (hk : 0 < k) : Monotone (r k) := by
  intro m n h
  obtain ⟨s, hs, fs, hc⟩ := extremizer hk m
  rw [← hc]
  refine card_le ?_ fs
  intro x hx
  exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hs hx)) h)

theorem r_le {k : ℕ} (hk : 0 < k) (N : ℕ) : r k N ≤ N := by
  obtain ⟨s, hs, _, hc⟩ := extremizer hk N
  rw [← hc]
  simpa only [Finset.card_range] using Finset.card_le_card hs

theorem r_pos {k N : ℕ} (hk : 2 ≤ k) (hN : 0 < N) : 0 < r k N := by
  have hs : ({0} : Finset ℕ) ⊆ Finset.range N :=
    Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hN)
  have hf : Free k {0} := by
    intro a d hd h
    have he := Finset.mem_singleton.mp (h 1 (by omega))
    rw [one_mul] at he
    omega
  exact lt_of_lt_of_le (by simp) (card_le hs hf)

theorem length_mono {k l : ℕ} (hk : 0 < k) (h : k ≤ l) (N : ℕ) : r k N ≤ r l N := by
  obtain ⟨s, hs, fs, hc⟩ := extremizer hk N
  rw [← hc]
  exact card_le hs (fun a d hd hp => fs a d hd (fun i hi => hp i (hi.trans_le h)))

theorem interval_add {k : ℕ} (hk : 0 < k) (M N : ℕ) :
    r k (M+N) ≤ r k M + r k N := by
  obtain ⟨s, hs, hf, hc⟩ := extremizer hk (M+N)
  let l := s.filter (fun x => x < M)
  let u := s.filter (fun x => ¬x < M)
  have left : l.card ≤ r k M := by
    apply card_le
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro a d hd h
      exact hf a d hd (fun i hi => (Finset.mem_filter.mp (h i hi)).1)
  have inj : Set.InjOn (fun x => x-M) (u : Set ℕ) := by
    intro x hx y hy h
    have := (Finset.mem_filter.mp (show x ∈ u from hx)).2
    have := (Finset.mem_filter.mp (show y ∈ u from hy)).2
    change x-M = y-M at h
    omega
  have right : u.card ≤ r k N := by
    rw [← Finset.card_image_of_injOn inj]
    apply card_le
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
      have h := Finset.mem_range.mp (hs hx₁)
      apply Finset.mem_range.mpr
      omega
    · intro a d hd h
      apply hf (M+a) d hd
      intro i hi
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (h i hi)
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
      change x-M = a+i*d at he
      rwa [show M+a+i*d = x by omega]
  have sizes : l.card + u.card = s.card :=
    Finset.card_filter_add_card_filter_not (fun x => x < M)
  omega

theorem multiple {a : ℕ} (ha : 3 ≤ a) (m L : ℕ) :
    r a (m*L) ≤ m * r a L := by
  induction m with
  | zero => simpa only [Nat.zero_mul] using r_le (k:=a) (by omega) 0
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (interval_add (by omega) _ _).trans (Nat.add_le_add_right ih _)


end
end Splice
end

section
namespace Splice
noncomputable section
open scoped Classical

def initial (A : Set ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun x => x ∈ A)

theorem mem_initial {A : Set ℕ} {m x : ℕ} (h : x ∈ initial A m) : x ∈ A := (Finset.mem_filter.mp h).2

def FreeSet (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → (∀ i : ℕ, i < k → a + i*d ∈ A) → False
end
end Splice
end

section
namespace Splice

theorem free_three_iff (s : Finset ℕ) : Free 3 s ↔ ThreeAPFree (s : Set ℕ) := by
  constructor
  · intro h x hx y hy z hz he
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · exfalso
      refine h x (y - x) (by omega) ?_
      intro i hi
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl|rfl|rfl
      · simpa using hx
      · rwa [one_mul, show x + (y - x) = y by omega]
      · rwa [show x + 2 * (y - x) = z by omega]
    · exact hxy
    · exfalso
      refine h z (y - z) (by omega) ?_
      intro i hi
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl|rfl|rfl
      · simpa using hz
      · rwa [one_mul, show z + (y - z) = y by omega]
      · rwa [show z + 2 * (y - z) = x by omega]
  · intro h a d hd hap
    have h0 := hap 0 (by decide)
    have h1 := hap 1 (by decide)
    have h2 := hap 2 (by decide)
    have he := h h0 h1 h2 (by omega)
    omega

theorem r_three_eq_rothNumberNat (N : ℕ) : r 3 N = rothNumberNat N := by
  apply le_antisymm
  · obtain ⟨s, hs, hf, hc⟩ := extremizer (k := 3) (by decide) N
    exact ThreeAPFree.le_rothNumberNat s ((free_three_iff s).mp hf)
      (fun _ hx => Finset.mem_range.mp (hs hx)) hc
  · obtain ⟨s, hs, hc, hf⟩ := rothNumberNat_spec N
    rw [← hc]
    exact card_le hs ((free_three_iff s).mpr hf)

#print axioms r_three_eq_rothNumberNat
end Splice
end

section
/-! Arbitrarily late scales where the density drops very little over a prescribed dilation.
The logarithmic estimate generalizes the argument of Uniform.beats in prefix_profiles. -/
namespace Splice
open Real

theorem geometric_lower (T : ℕ) (hT : 2 ≤ T) (q C : ℝ) (hq : 0 < q) (ht : q < T)
    (hc : 0 < C) (J : ℕ) :
    ∃ j ≥ J, C * q^j < (r 3 (T^j) : ℝ) := by
  let t := log T - log q
  have hp : 0 < t := sub_pos.mpr (Real.log_lt_log hq ht)
  obtain ⟨j,hj⟩ := exists_nat_gt (max (J : ℝ) (max (2*log C / t) (64*log T / t^2)))
  obtain ⟨ja,jb⟩ := max_lt_iff.mp hj
  obtain ⟨jc,jd⟩ := max_lt_iff.mp jb
  have jpos : (0 : ℝ) < j := lt_of_le_of_lt (Nat.cast_nonneg J) ja
  have h₀ : 0 < T := by omega
  have logT : 0 < log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have u := (div_lt_iff₀ hp).mp jc
  have v := mul_lt_mul_of_pos_left ((div_lt_iff₀ (pow_pos hp 2)).mp jd) jpos
  have k : 8 * √((j:ℝ)*log T) < (j:ℝ)*t := by
    have h := Real.sq_sqrt (mul_pos jpos logT).le
    apply lt_of_pow_lt_pow_left₀ 2 (mul_pos jpos hp).le
    nlinarith only [h,v]
  refine ⟨j, (show J < j by exact_mod_cast ja).le, ?_⟩
  rw [r_three_eq_rothNumberNat]
  refine lt_of_lt_of_le ?_ (@Behrend.roth_lower_bound (T^j))
  push_cast
  rw [← Real.log_lt_log_iff (by positivity : 0 < C * q ^ j) (by positivity)]
  rw [Real.log_mul hc.ne' (pow_pos hq _).ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow, Real.log_pow]
  unfold t at u k
  linarith only [u,k]

theorem flat (T : ℕ) (hT : 2 ≤ T) (δ : ℝ) (hδ : 0 < δ) (J : ℕ) :
    ∃ m : ℕ, J ≤ m ∧ 0 < m ∧ (1-δ) * T * (r 3 m : ℝ) ≤ r 3 (T*m) := by
  by_contra! h
  let q : ℝ := max 1 ((1-δ)*T)
  have hT' : 1 < (T:ℝ) := by exact_mod_cast (show 1 < T by omega)
  have h₀ : 0 < T := by omega
  have hq : 1 ≤ q := le_max_left _ _
  have ht : q < T := max_lt hT' (by nlinarith)
  let C := (r 3 (T^J) : ℝ)
  have hc : 0 < C := Nat.cast_pos.mpr (r_pos (by decide) (by positivity))
  obtain ⟨j,hj,big⟩ := geometric_lower T hT q C (by linarith) ht hc J
  have v : ∀ i ≥ J, (r 3 (T^i) : ℝ) ≤ C * q^i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact le_mul_of_one_le_right hc.le (one_le_pow₀ hq)
    | succ i hi ih =>
      have hji : J ≤ T^i := hi.trans (Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_left hT i))
      calc
        (r 3 (T^(i+1)) : ℝ) ≤ (1-δ)*T*(r 3 (T^i) : ℝ) := by
          rw [pow_succ']
          exact (h _ hji (by positivity)).le
        _ ≤ q * (r 3 (T^i) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
        _ ≤ q * (C * q^i) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = C * q^(i+1) := by ring
  exact (v j hj).not_gt big

#print axioms geometric_lower
#print axioms flat
end Splice
end

section
/-! A finite interval cover for nonuniform separated block schedules. -/

namespace Splice

def Cover (A : Set ℕ) (n : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ y ∈ A, y < n → ∃ p ∈ l, p.1 ≤ y ∧ y < p.1+p.2

variable {A : Set ℕ} {a b : ℕ → ℕ}

private theorem block_earlier (hb : b 0 = 1) (ha : ∀ i, 2*b i ≤ a i)
    (hw : ∀ i, a i < b (i+1))
    (hs : ∀ y ∈ A, y = 0 ∨ ∃ i, a i ≤ y ∧ y < b (i+1)) :
    ∀ i y, y ∈ A → y < a i → y < b i := by
  have bm : StrictMono b := strictMono_nat_of_lt_succ (fun i => by
    have := ha i
    have := hw i
    omega)
  intro i y hy hyi
  rcases hs y hy with rfl|⟨j,hj,hj'⟩
  · have := bm.monotone (Nat.zero_le i)
    omega
  by_cases h : j < i
  · exact hj'.trans_le (bm.monotone h)
  by_cases h' : j = i
  · subst j
    omega
  have hv := bm.monotone (show i+1 ≤ j by omega)
  have := ha j
  have := hw i
  omega

private theorem block_tail (ha : ∀ i, 2*b i ≤ a i) (hw : ∀ i, a i < b (i+1))
    (hu : ∀ i, b (i+1)+b i ≤ 2*a i) (he : ∀ i y, y ∈ A → y < a i → y < b i)
    (h i : ℕ) (hi : h ≤ i) :
    ∃ l : List (ℕ × ℕ), Cover A (b i) l ∧ l.length ≤ h+1 ∧
      2*(l.map Prod.snd).sum ≤ b i + b (i-h) ∧ 2^h*b (i-h) ≤ b i := by
  induction h generalizing i with
  | zero =>
    refine ⟨[(0,b i)], ?_, by simp, by simp [two_mul], by simp⟩
    intro y _ hy
    exact ⟨(0,b i),by simp, Nat.zero_le y,by simpa using hy⟩
  | succ h ih =>
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨l,hcov,hlen,hwidth,hscale⟩ := ih i (by omega)
      let p := (a i, b (i+1)-a i)
      have hw' := hw i
      have hu' := hu i
      have ha' := ha i
      refine ⟨p::l, ?_, ?_, ?_, ?_⟩
      · intro y hy hyi
        by_cases hlow : y < a i
        · obtain ⟨q,hq,hq'⟩ := hcov y hy (he i y hy hlow)
          exact ⟨q,List.mem_cons_of_mem _ hq,hq'⟩
        · exact ⟨p, List.mem_cons_self, by unfold p; dsimp; omega,
            by unfold p; dsimp; omega⟩
      · rw [List.length_cons]
        omega
      · simp only [List.map_cons, List.sum_cons, p, Nat.succ_sub_succ_eq_sub]
        omega
      · rw [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]
        omega

/-- For any x beyond the first h stages there is a cut between x and 4x
where h+1 intervals cover the support at width fraction at most 1/4+2⁻ʰ. -/
theorem blocks_cover (hb : b 0 = 1) (ha : ∀ i, 2*b i ≤ a i)
    (hw : ∀ i, a i < b (i+1)) (hu : ∀ i, b (i+1)+b i ≤ 2*a i)
    (hs : ∀ y ∈ A, y = 0 ∨ ∃ i, a i ≤ y ∧ y < b (i+1))
    (h x : ℕ) (hx : 2*b h ≤ x) :
    ∃ n : ℕ, x ≤ n ∧ n ≤ 4*x ∧ ∃ l : List (ℕ × ℕ), Cover A n l ∧
      l.length ≤ h+1 ∧ 4*2^h*(l.map Prod.snd).sum ≤ (2^h+4)*n := by
  have bm : StrictMono b := strictMono_nat_of_lt_succ (fun i => by
    have := ha i
    have := hw i
    omega)
  have ex : ∃ i, x ≤ a i := by
    have : x ≤ b x := bm.id_le x
    exact ⟨x,this.trans (by have := ha x; omega)⟩
  let i := Nat.find ex
  have hi : x ≤ a i := Nat.find_spec ex
  have hhi : h ≤ i := by
    by_contra! no
    have := bm.monotone (show i+1 ≤ h by omega)
    have := hw i
    omega
  have hbi : 2*b i ≤ 4*x := by
    cases ei : i with
    | zero =>
      have := bm.monotone (Nat.zero_le h)
      omega
    | succ j =>
      have hj : j < Nat.find ex := by change j < i; omega
      have hprev : ¬x ≤ a j := Nat.find_min ex hj
      have := hu j
      omega
  let n := min (a i) (4*x)
  have hn : 2*b i ≤ n := le_min (ha i) hbi
  have he := block_earlier hb ha hw hs
  obtain ⟨l,hcov,hlen,hwidth,hscale⟩ := block_tail ha hw hu he h i hhi
  refine ⟨n, le_min hi (by omega), min_le_right _ _, l, ?_, hlen, ?_⟩
  · intro y hy hyn
    exact hcov y hy (he i y hy (hyn.trans_le (min_le_left _ _)))
  · have h₁ := Nat.mul_le_mul_left (2^h) hwidth
    have h₂ := Nat.mul_le_mul_left (2^h) hn
    rw [Nat.mul_add, mul_left_comm (2^h) 2] at h₁
    rw [mul_left_comm (2^h) 2] at h₂
    rw [mul_assoc, add_mul]
    omega

#print axioms blocks_cover
end Splice
end

section
/-! Prefix counts from covers by intervals of arbitrary integer widths. -/
namespace Splice

def Fits (A : Set ℕ) (n : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ y ∈ A, y < n → ∃ p ∈ l, p.1 ≤ y ∧ y < p.1+p.2

private theorem interval_weight {m w : ℕ} (hm : 0 < m) :
    m * r 3 w ≤ (w+m) * r 3 m := by
  have space : w ≤ (w/m+1)*m := by
    rw [Nat.succ_mul, Nat.mul_comm (w/m)]
    have := Nat.div_add_mod w m
    have := Nat.mod_lt w hm
    omega
  have cost : m*(w/m+1) ≤ w+m := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h := (mono (show 0 < 3 by decide) space).trans (multiple le_rfl (w/m+1) m)
  exact (Nat.mul_le_mul_left _ h).trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ cost)

private theorem interval_piece {s : Finset ℕ} {a w : ℕ} (hf : Free 3 s)
    (hp : ∀ y ∈ s, a ≤ y ∧ y < a+w) : s.card ≤ r 3 w := by
  have inj : Set.InjOn (fun x => x-a) (s : Set ℕ) := by
    intro x hx y hy h
    have := hp x hx
    have := hp y hy
    change x-a = y-a at h
    omega
  rw [← Finset.card_image_of_injOn inj]
  apply card_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have := hp y hy
    apply Finset.mem_range.mpr
    omega
  · intro c d hd h
    apply hf (a+c) d hd
    intro i hi
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (h i hi)
    have := hp y hy
    change y-a = c+i*d at he
    rwa [show a+c+i*d = y by omega]

private theorem finset_cover_bound {m : ℕ} (hm : 0 < m) (l : List (ℕ × ℕ))
    (s : Finset ℕ) (hf : Free 3 s)
    (hl : ∀ y ∈ s, ∃ p ∈ l, p.1 ≤ y ∧ y < p.1+p.2) :
    m * s.card ≤ ((l.map Prod.snd).sum + m*l.length) * r 3 m := by
  induction l generalizing s with
  | nil =>
    have h : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨p,hp,_⟩ := hl y hy
      exact List.not_mem_nil hp
    simp [h]
  | cons p l ih =>
    let P := fun y : ℕ => p.1 ≤ y ∧ y < p.1+p.2
    let u := s.filter P
    let v := s.filter (fun y => ¬ P y)
    have cu : u.card ≤ r 3 p.2 := by
      apply interval_piece (a := p.1)
      · intro a d hd h
        exact hf a d hd (fun i hi => (Finset.mem_filter.mp (h i hi)).1)
      · exact fun y hy => (Finset.mem_filter.mp hy).2
    have fv : Free 3 v := by
      intro a d hd h
      exact hf a d hd (fun i hi => (Finset.mem_filter.mp (h i hi)).1)
    have cv := ih v fv (by
      intro y hy
      obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hy
      obtain ⟨q,hq,hqy⟩ := hl y hs
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hn hqy).elim
      · exact ⟨q,hq,hqy⟩)
    have sizes : u.card + v.card = s.card := Finset.card_filter_add_card_filter_not P
    have first := (Nat.mul_le_mul_left m cu).trans (interval_weight hm)
    rw [← sizes, Nat.mul_add, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    refine (Nat.add_le_add first cv).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

theorem cover_bound {A : Set ℕ} {n m : ℕ} {l : List (ℕ × ℕ)}
    (hf : FreeSet 3 A) (hm : 0 < m) (hl : Fits A n l) :
    m * (initial A n).card ≤ ((l.map Prod.snd).sum + m*l.length) * r 3 m := by
  classical
  apply finset_cover_bound hm l
  · intro a d hd h
    exact hf a d hd (fun i hi => mem_initial (h i hi))
  · intro y hy
    exact hl y (mem_initial hy) (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)

#print axioms cover_bound
end Splice
end

section
/-!
A quarter ceiling on the lower prefix ratio for variable separated blocks.
The support assumptions are essential to the scope of this theorem.
-/
namespace Splice
open Filter

private theorem cut_density {n t : ℕ} (hn : 0 < n) :
    (n : ℝ) * r 3 t ≤ ((t : ℝ) + n) * r 3 n := by
  have space : t ≤ (t/n+1)*n := by
    rw [Nat.succ_mul, Nat.mul_comm (t/n)]
    have := Nat.div_add_mod t n
    have := Nat.mod_lt t hn
    omega
  have cost : n*(t/n+1) ≤ t+n := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h := (mono (show 0 < 3 by decide) space).trans (multiple le_rfl (t/n+1) n)
  have e : n * r 3 t ≤ (t + n) * r 3 n := (Nat.mul_le_mul_left n h).trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ cost)
  exact_mod_cast e

private theorem ratio_transfer {η m n T u v w S : ℝ}
    (hm : 0 < m) (hn : 0 < n) (ht : 0 < T) (hw : 0 < w)
    (he : 0 < η) (he' : η ≤ 1/4)
    (cut : m * S ≤ ((1/4 + 2*η) * n) * u)
    (flat' : (1-η)*T*u ≤ v)
    (big : n*v ≤ (T*m+n)*w)
    (tiny : n ≤ η*(T*m)) :
    S / w ≤ 1/4 + 6*η := by
  have hη : 0 < 1 - η := by linarith
  have coeff : (1/4 + 2*η)*(1+η) ≤ (1-η)*(1/4 + 6*η) := by
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')]
  apply (div_le_iff₀ hw).mpr
  apply le_of_mul_le_mul_left _ (show 0 < ((1-η)*T)*m by positivity)
  calc
    _ = ((1-η)*T)*(m*S) := by ring
    _ ≤ ((1-η)*T)*(((1/4 + 2*η) * n) * u) :=
      mul_le_mul_of_nonneg_left cut (by positivity)
    _ = ((1/4+2*η)*n) * ((1-η)*T*u) := by ring
    _ ≤ ((1/4+2*η)*n)*v := mul_le_mul_of_nonneg_left flat' (by positivity)
    _ = (1/4+2*η)*(n*v) := by ring
    _ ≤ (1/4+2*η)*((T*m+n)*w) := mul_le_mul_of_nonneg_left big (by positivity)
    _ ≤ (1/4+2*η)*((T*m+η*(T*m))*w) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add_right tiny _) hw.le) (by positivity)
    _ = ((1/4+2*η)*(1+η))*(T*m*w) := by ring
    _ ≤ ((1-η)*(1/4+6*η))*(T*m*w) :=
      mul_le_mul_of_nonneg_right coeff (by positivity)
    _ = _ := by ring

variable {A : Set ℕ} {a b : ℕ → ℕ}

private theorem small_cut {h D m n : ℕ} {l : List (ℕ × ℕ)} {η : ℝ}
    (hf : FreeSet 3 A) (hm : 0 < m) (he : 0 < η)
    (hd : (h:ℝ)+1 ≤ η*D) (hh : 1 ≤ η*2^h)
    (hx : D*m ≤ n) (hc : Cover A n l) (hl : l.length ≤ h+1)
    (hw : 4*2^h*(l.map Prod.snd).sum ≤ (2^h+4)*n) :
    (m:ℝ) * (initial A n).card ≤ ((1/4+2*η)*(n:ℝ))*r 3 m := by
  let w : ℝ := (l.map Prod.snd).sum
  have width : 4*(2:ℝ)^h*w ≤ (2^h+4)*n := by
    unfold w
    exact_mod_cast hw
  have hw' : w ≤ (1/4+η)*n := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*(2:ℝ)^h by positivity)
    nlinarith only [width, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)]
  have len : (l.length:ℝ) ≤ (h:ℝ)+1 := by exact_mod_cast hl
  have hx' : (D:ℝ)*m ≤ n := by exact_mod_cast hx
  have extra : (m:ℝ)*l.length ≤ η*n := by
    calc
      _ ≤ (m:ℝ)*(η*D) := mul_le_mul_of_nonneg_left (len.trans hd) (Nat.cast_nonneg m)
      _ = η*((D:ℝ)*m) := by ring
      _ ≤ η*n := mul_le_mul_of_nonneg_left hx' he.le
  have bound : (m:ℝ) * (initial A n).card ≤ (w+(m:ℝ)*l.length)*r 3 m := by
    unfold w
    exact_mod_cast cover_bound (l := l) hf hm hc
  exact bound.trans (mul_le_mul_of_nonneg_right (by linarith only [hw', extra]) (Nat.cast_nonneg _))

/-- A whole multiplicative window of cuts, simultaneous in all admissible sets.
The start X is independent of the schedules. The cut n may depend on the
schedule and x, but is chosen before the set A. -/
theorem quarter_windows (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℕ, ∀ L : ℕ, 1 ≤ L → ∀ J : ℕ, ∃ X : ℕ, J ≤ X ∧ 0 < X ∧
    ∀ a b : ℕ → ℕ, b 0 = 1 → (∀ i, 2*b i ≤ a i) →
      (∀ i, a i < b (i+1)) → (∀ i, b (i+1)+b i ≤ 2*a i) →
    ∀ x : ℕ, X ≤ x → x ≤ L*X → 2*b h ≤ x →
      ∃ n : ℕ, x ≤ n ∧ n ≤ 4*x ∧
      ∀ A : Set ℕ, FreeSet 3 A →
        (∀ y ∈ A, y = 0 ∨ ∃ i, a i ≤ y ∧ y < b (i+1)) →
        ((initial A n).card:ℝ) / r 3 n ≤ 1/4 + ε := by
  let η : ℝ := min (1/4) (ε/6)
  have he : 0 < η := lt_min (by norm_num) (by positivity)
  have he' : η ≤ 1/4 := min_le_left _ _
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < η)
    (by norm_num : (1:ℝ)/2 < 1)
  have hh' : 1 ≤ η*2^h := by
    rw [div_pow, one_pow] at hh
    exact ((div_lt_iff₀ (by positivity)).mp hh).le
  refine ⟨h, ?_⟩
  intro L hL J
  obtain ⟨D,hD⟩ := exists_nat_gt (((h:ℝ)+1)/η)
  have hd : (h:ℝ)+1 ≤ η*D := by
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp hD).le
  have hD' : 0 < D := Nat.cast_pos.mp (lt_trans (by positivity) hD)
  have hηD : 1 ≤ η*D := by linarith [Nat.cast_nonneg (α := ℝ) h]
  let T := 4*L*D*D
  have ht : 2 ≤ T := by
    unfold T
    have u := Nat.mul_le_mul_left (4*L) (show 1 ≤ D from hD')
    have v := Nat.mul_le_mul_left (4*L*D) (show 1 ≤ D from hD')
    omega
  obtain ⟨m,hm',hm,hflat⟩ := flat T ht η he J
  have hdm : m ≤ D*m := Nat.le_mul_of_pos_left m hD'
  refine ⟨D*m, hm'.trans hdm, hm.trans_le hdm, ?_⟩
  intro a b hb ha hw hu x hx hxl hxh
  let U : Set ℕ := {y | y = 0 ∨ ∃ i, a i ≤ y ∧ y < b (i+1)}
  obtain ⟨n,hn,hn',l,hc,hl,hwidth⟩ := blocks_cover (A := U) hb ha hw hu
    (fun _ hy => hy) h x hxh
  refine ⟨n,hn,hn',?_⟩
  intro A hf hs
  have hcA : Cover A n l := fun y hy => hc y (hs y hy)
  have hnpos : 0 < n := hm.trans_le (hdm.trans (hx.trans hn))
  have htiny : (n:ℝ) ≤ η*((T:ℝ)*m) := by
    have k : n ≤ 4*(L*(D*m)) := hn'.trans (Nat.mul_le_mul_left 4 hxl)
    have hk : (n:ℝ) ≤ 4*((L:ℝ)*(D*m:ℝ)) := by exact_mod_cast k
    unfold T
    push_cast
    nlinarith only [hk,mul_le_mul_of_nonneg_right hηD
      (show (0:ℝ) ≤ 4*((L:ℝ)*(D*m:ℝ)) by positivity)]
  have hbig := cut_density (t := T*m) hnpos
  rw [Nat.cast_mul] at hbig
  have hcut := small_cut hf hm he hd hh' (hx.trans hn) hcA hl hwidth
  have htpos : (0:ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hwpos : (0:ℝ) < r 3 n := Nat.cast_pos.mpr (r_pos (by decide) hnpos)
  have hratio := ratio_transfer (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hnpos) htpos
    hwpos he he' hcut hflat hbig htiny
  apply hratio.trans
  linarith only [show η ≤ ε/6 from min_le_right _ _]

theorem variable_blocks_late (hf : FreeSet 3 A)
    (hb : b 0 = 1) (ha : ∀ i, 2*b i ≤ a i)
    (hw : ∀ i, a i < b (i+1)) (hu : ∀ i, b (i+1)+b i ≤ 2*a i)
    (hs : ∀ y ∈ A, y = 0 ∨ ∃ i, a i ≤ y ∧ y < b (i+1))
    (ε : ℝ) (hε : 0 < ε) (J : ℕ) :
    ∃ n ≥ J, 0 < n ∧ ((initial A n).card:ℝ) / r 3 n ≤ 1/4 + ε := by
  obtain ⟨h,k⟩ := quarter_windows ε hε
  obtain ⟨X,hX,hpos,w⟩ := k 1 le_rfl (max J (2*b h))
  obtain ⟨n,hn,_,v⟩ := w a b hb ha hw hu X le_rfl (by simp) ((le_max_right _ _).trans hX)
  exact ⟨n, (le_max_left _ _).trans (hX.trans hn), hpos.trans_le hn, v A hf hs⟩

/-- Quarter ceiling for every three-free set with the indicated support. -/
theorem variable_blocks_liminf (hf : FreeSet 3 A)
    (hb : b 0 = 1) (ha : ∀ i, 2*b i ≤ a i)
    (hw : ∀ i, a i < b (i+1)) (hu : ∀ i, b (i+1)+b i ≤ 2*a i)
    (hs : ∀ y ∈ A, y = 0 ∨ ∃ i, a i ≤ y ∧ y < b (i+1)) :
    liminf (fun n => ((initial A n).card:ℝ) / r 3 n) atTop ≤ 1/4 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply liminf_le_of_frequently_le
  · apply frequently_atTop.mpr
    intro J
    obtain ⟨n,hn,_,h⟩ := variable_blocks_late hf hb ha hw hu hs ε hε J
    exact ⟨n,hn,h⟩
  · refine ⟨0, eventually_map.mpr (Eventually.of_forall ?_)⟩
    intro n
    change (0 : ℝ) ≤ ((initial A n).card : ℝ) / r 3 n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

#print axioms quarter_windows
#print axioms variable_blocks_late
#print axioms variable_blocks_liminf
end Splice
end
