import Uniform
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TwoBands
open Uniform

def pre (S : List Nat) (n : Nat) := S.filter (fun x => decide (x < n))
def late (S : List Nat) (n : Nat) := S.filter (fun x => decide (n ≤ x))

theorem halves (T : List Nat) (m : Nat) :
    (pre T m).length + (late T m).length = T.length := by
  induction T with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a < m
    · have h' : ¬ m ≤ a := by omega
      simp [pre,late,h,h'] at ih ⊢
      omega
    · have h' : m ≤ a := by omega
      simp [pre,late,h,h'] at ih ⊢
      omega

theorem clip {T : List Nat} {n : Nat} (g : Good T n) (m : Nat) :
    Good (pre T m) m := by
  refine ⟨g.1.sublist (List.filter_sublist ..), ?_, ?_⟩
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro x hx y hy z hz
    exact g.2.2 x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 z (List.mem_filter.mp hz).1

theorem part {T : List Nat} {n x y : Nat} (g : Good T n) (he : n = x+y) :
    T.length ≤ (pre T x).length + r y := by
  subst n
  exact (cut x y T g).2

theorem tailbound {T : List Nat} {n x y : Nat} (g : Good T n) (he : n = x+y) :
    (late T x).length ≤ r y := by
  have := part g he
  have := halves T x
  omega

theorem many (k m : Nat) : r (k*m) ≤ k*r m := by
  induction k with
  | zero => simpa using r_le 0
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact Nat.le_trans (subadd _ _) (Nat.add_le_add_right ih _)

theorem sn {n x k m : Nat} (h : n ≤ k*m+x) :
    r n ≤ k*r m+r x := by
  exact Nat.le_trans (mono h) (Nat.le_trans (subadd _ _) (Nat.add_le_add_right (many k m) _))

def keep (m : Nat) (T : List Nat) :=
  T.filter (fun x => decide (x < m ∨ 4*m ≤ x))
def bands (m : Nat) (S T : List Nat) := joinBlock S (keep m T) m

theorem band_good {m : Nat} {S T : List Nat}
    (s : Good S m) (t : Good T (9*m)) : Good (bands m S T) (11*m) := by
  have mem : ∀ x ∈ bands m S T, (x ∈ S ∧ x < m) ∨
      (∃ a ∈ T, x = 2*m+a ∧ a < 9*m ∧ (a < m ∨ 4*m ≤ a)) := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact .inl ⟨h,s.2.1 _ h⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨h1,h2⟩ := List.mem_filter.mp ha
    exact .inr ⟨a,h1,rfl,t.2.1 _ h1,of_decide_eq_true h2⟩
  refine ⟨?_,?_,?_⟩
  · rw [bands,joinBlock,List.Nodup,List.pairwise_append,List.pairwise_map]
    have hn : (keep m T).Nodup := t.1.sublist (List.filter_sublist ..)
    refine ⟨s.1,hn.imp ?_,?_⟩
    · intro x y h
      omega
    · intro x hx y hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
      have := s.2.1 x hx
      omega
  · intro x hx
    rcases mem x hx with ⟨_,_⟩ | ⟨a,_,_,_,_⟩ <;> omega
  · intro x hx y hy z hz xy yz eq
    rcases mem x hx with ⟨sx,xn⟩ | ⟨u,tu,eu,un,hu⟩ <;>
      rcases mem y hy with ⟨sy,yn⟩ | ⟨v,tv,ev,vn,hv⟩ <;>
      rcases mem z hz with ⟨sz,zn⟩ | ⟨w,tw,ew,wn,hw⟩ <;> try omega
    · exact s.2.2 x sx y sy z sz xy yz eq
    · exact t.2.2 u tu v tv w tw (by omega) (by omega) (by omega)

theorem band_size {m : Nat} {S T : List Nat} (t : Good T (9*m)) :
    S.length + T.length ≤ (bands m S T).length + 3*r m := by
  have h := part (clip t (4*m)) (show 4*m=m+3*m by omega)
  have eq1 : pre (pre T (4*m)) m = pre T m := by
    simp only [pre,List.filter_filter]
    apply List.filter_congr
    intro u _
    by_cases h1 : u < m
    · have h2 : u < 4*m := by omega
      simp [h1,h2]
    · simp [h1]
  rw [eq1] at h
  have eq2 : (keep m T).length = (pre T m).length + (late T (4*m)).length := by
    clear h eq1 t
    induction T with
    | nil => rfl
    | cons a T ih =>
      have hh := ih
      by_cases a1 : a < m
      · have a2 : ¬ 4*m ≤ a := by omega
        simp [keep,pre,late,a1,a2] at hh ⊢
        omega
      · by_cases a2 : 4*m ≤ a <;> simp [keep,pre,late,a1,a2] at hh ⊢ <;> omega
  have h2 := halves T (4*m)
  have h3 := many 3 m
  simp only [bands,joinBlock,List.length_append,List.length_map]
  omega

end TwoBands
