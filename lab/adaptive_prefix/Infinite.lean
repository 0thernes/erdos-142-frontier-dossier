import Estimates
set_option autoImplicit false
namespace TwoBands
open Uniform

noncomputable def blocks : Nat → List Nat
  | 0 => [0]
  | j+1 => bands (11^j) (blocks j) (extremal (9*11^j))

noncomputable def losses : Nat → Nat
  | 0 => 0
  | j+1 => losses j + lag (11^j)

noncomputable def budget : Nat → Nat
  | 0 => 2
  | j+1 => budget j + 20*r (11^j)

theorem ok (j : Nat) : Covers (11^j) (budget j) (losses j) (blocks j) := by
  induction j with
  | zero =>
    have hz := r_le 0
    have h := r_le 1
    simp only [Nat.pow_zero,blocks,budget,losses]
    refine ⟨by simp [Good,Free],?_,by simp; omega⟩
    intro x hx
    have a := r_le x
    have b := r_le (1-x)
    omega
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm (11^j),budget,losses,blocks]
    exact extend ih (extremal_spec _).1 (extremal_spec _).2

theorem grows {i j : Nat} (h : i ≤ j) : blocks i ⊆ blocks j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro x hx
    rw [Nat.add_succ,blocks,bands,joinBlock]
    exact List.mem_append.mpr (.inl (ih hx))

def witness (x : Nat) := ∃ j, x ∈ blocks j

theorem no_triple : ∀ x y z, witness x → witness y → witness z →
    x < y → y < z → x+z ≠ 2*y := by
  rintro x y z ⟨i,hx⟩ ⟨j,hy⟩ ⟨k,hz⟩
  exact (ok (i+j+k)).1.2.2 x (grows (by omega : i ≤ i+j+k) hx)
    y (grows (by omega : j ≤ i+j+k) hy) z (grows (by omega : k ≤ i+j+k) hz)

theorem all_cuts (j n : Nat) (h : 11^j ≤ n) (h' : n ≤ 11^(j+1)) :
    4*r n ≤ 15*count witness n + 15*losses (j+1) := by
  classical
  rw [Nat.pow_succ, Nat.mul_comm (11^j)] at h'
  have w := inside (ok j) (extremal_spec _).1 (extremal_spec _).2 h h'
  have u : (pre (blocks (j+1)) n).length ≤ count witness n := by
    unfold count
    apply ((clip (ok (j+1)).1 n).1.length_le_of_subset)
    intro x hx
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (of_decide_eq_true b),
      decide_eq_true (show witness x from ⟨j+1,a⟩)⟩
  rw [losses]
  rw [blocks] at u
  omega

theorem pos11 (J : Nat) : 0 < (11:Nat)^J := by
  induction J with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

theorem uniform_escape (C J : Nat) (_hc : 60 < C)
    (small : ∀ j ≥ J, C*losses (j+1) ≤ r (11^j)) :
    ∃ A : Nat → Prop, (∀ x y z, A x → A y → A z → x < y → y < z → x+z ≠ 2*y) ∧
      ∀ n ≥ 11^J, (4*C-15)*r n ≤ 15*C*count A n := by
  refine ⟨witness,no_triple,?_⟩
  intro n lo
  have cover : ∃ j ≥ J, 11^j ≤ n ∧ n ≤ 11^(j+1) := by
    induction n with
    | zero => have := pos11 J; omega
    | succ n ih =>
      by_cases he : n+1=11^J
      · exact ⟨J,by omega,by omega,by rw [Nat.pow_succ]; omega⟩
      obtain ⟨j,hj,hl,hr⟩ := ih (by omega)
      by_cases ha : n+1 ≤ 11^(j+1)
      · exact ⟨j,hj,by omega,ha⟩
      have hlast : 11^(j+1) = n := by omega
      have hp := pos11 (j+1)
      refine ⟨j+1,by omega, by omega,?_⟩
      rw [Nat.pow_succ 11 (j+1),hlast]
      omega
  obtain ⟨j,hj,l,u⟩ := cover
  have t := Nat.mul_le_mul_left C (all_cuts j n l u)
  have e := Nat.le_trans (small j hj) (mono l)
  rw [Nat.mul_add,Nat.mul_left_comm C 4,Nat.mul_left_comm C 15,
      Nat.mul_left_comm C 15] at t
  rw [Nat.sub_mul,Nat.mul_assoc,Nat.mul_assoc]
  omega


theorem grow11 (m : Nat) : 4*r m ≤ r (11*m) := by
  have h := double m
  have u := double (3*m)
  have v := mono (show 3*(3*m) ≤ 11*m by omega)
  omega

theorem index_le (j : Nat) : j+1 ≤ r (11^j) := by
  induction j with
  | zero => exact r_pos 1 (by omega)
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_comm (11^j)]
    have := grow11 (11^j)
    omega

theorem unbounded : ∀ K, ∃ x, K ≤ x ∧ witness x := by
  intro K
  let m := 11^K
  obtain ⟨s,eq⟩ := extremal_spec (9*m)
  have g := band_size (S:=blocks K) s
  simp only [bands,joinBlock,List.length_append,List.length_map] at g
  have h := double m
  have u := double (3*m)
  rw [show 3*(3*m)=9*m by omega] at u
  have v : K+1 ≤ r m := index_le K
  have hn : 0 < (keep m (extremal (9*m))).length := by omega
  obtain ⟨a,ha⟩ : ∃ a, a ∈ keep m (extremal (9*m)) := by
    cases e : keep m (extremal (9*m)) with
    | nil => rw [e] at hn; simp at hn
    | cons a as => exact ⟨a,by simp⟩
  have := r_le m
  refine ⟨2*m+a,by omega,K+1,?_⟩
  rw [blocks,bands,joinBlock]
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))

theorem memory_bound (J : Nat)
    (reg : ∀ j ≥ J, 84*lag (11^j) ≤ r (11^j)) (j : Nat) (hj : J ≤ j) :
    63*losses (j+1) ≤ r (11^j)+63*losses J := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction k with
  | zero =>
    have := reg J (by omega)
    simp only [Nat.add_zero,losses]
    omega
  | succ k ih =>
    have h := reg (J+(k+1)) (by omega)
    have g := grow11 (11^(J+k))
    rw [← Nat.add_assoc,Nat.pow_succ,Nat.mul_comm (11^(J+k))] at h
    rw [losses,← Nat.add_assoc,Nat.pow_succ,Nat.mul_comm (11^(J+k))]
    omega

/-- A single endpoint test on the true maxima implies a strict improvement. -/
theorem nine_test (J : Nat)
    (h : ∀ j ≥ J, 755*r (11^j) ≤ 84*r (9*11^j)) :
    ∃ A : Nat → Prop, (∀ x y z, A x → A y → A z → x < y → y < z → x+z ≠ 2*y) ∧
      ∃ N, ∀ n ≥ N, 233*r n ≤ 930*count A n := by
  have h' : ∀ j ≥ J, 84*lag (11^j) ≤ r (11^j) := by
    intro j hj
    have := h j hj
    unfold lag
    omega
  let k := J+3906*losses J
  obtain ⟨A,hA,hp⟩ := uniform_escape 62 k (by decide) (by
    intro j hj
    unfold k at hj
    have t := memory_bound J h' j (by omega)
    have u := index_le j
    omega)
  exact ⟨A,hA,11^k,hp⟩

#print axioms unbounded
#print axioms no_triple
#print axioms all_cuts
#print axioms uniform_escape
#print axioms memory_bound
#print axioms nine_test
end TwoBands
