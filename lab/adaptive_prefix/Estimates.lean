import Bands
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TwoBands
open Uniform

def Cost (m b : Nat) : Prop := ∀ x, x ≤ m → r x + 2*r (m-x) ≤ b

theorem cap {m x k : Nat} (h : x ≤ k*m) : r x ≤ k*r m :=
  Nat.le_trans (mono h) (many k m)

theorem cost_min {m b : Nat} (hc : Cost m b) : 2*r m ≤ b := by
  have h := hc 0 (by omega)
  rw [Nat.sub_zero] at h
  omega

theorem cost_next {m b : Nat} (hc : Cost m b) :
    Cost (11*m) (b+20*r m) := by
  intro x hx
  have := cost_min hc
  by_cases h : x ≤ m
  · have hh := hc x h
    have h' := sn (show 11*m-x ≤ 10*m+(m-x) by omega)
    omega
  have hm : 0 < m := by omega
  let k := x / m
  have h1 : k*m ≤ x := Nat.div_mul_le_self x m
  have h2 : x < (k+1)*m := by
    have eq := Nat.mod_add_div x m
    have := Nat.mod_lt x hm
    rw [Nat.succ_mul,Nat.mul_comm k m]
    unfold k
    omega
  have hk : 1 ≤ k := by
    apply Nat.pos_of_ne_zero
    intro hk
    rw [hk] at h2
    omega
  by_cases he : k ≤ 11
  · have h3 : 11*m-x ≤ (11-k)*m := by rw [Nat.sub_mul]; omega
    have p := cap (Nat.le_of_lt h2)
    have q := cap h3
    have d := Nat.mul_le_mul_right (r m) hk
    have hi := Nat.mul_le_mul_right (r m) he
    rw [Nat.succ_mul] at p
    rw [Nat.sub_mul] at q
    omega
  · have u := Nat.mul_le_mul_right m (show 12 ≤ k by omega)
    omega

noncomputable def lag (m : Nat) := 9*r m-r (9*m)

theorem hole {m : Nat} {S T : List Nat} {n : Nat} (s : Good S m)
    (h : 3*m ≤ n) (h' : n ≤ 6*m) :
    pre (bands m S T) n = pre (bands m S T) (6*m) := by
  unfold pre
  apply List.filter_congr
  intro u hu
  by_cases he : u < 3*m
  · simp [show u < n by omega,show u < 6*m by omega]
  rcases List.mem_append.mp hu with hs|ht
  · exact False.elim (by have := s.2.1 u hs; omega)
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    have hvv : v < m ∨ 4*m ≤ v := of_decide_eq_true (List.mem_filter.mp hv).2
    simp [show ¬ 2*m+v < n by omega,show ¬ 2*m+v < 6*m by omega]

def Covers (m b e : Nat) (S : List Nat) : Prop :=
  Good S m ∧ Cost m b ∧ 4*b+r m ≤ 15*S.length+15*e

theorem extend {m b e : Nat} {S T : List Nat}
    (h : Covers m b e S) (t : Good T (9*m)) (te : T.length = r (9*m)) :
    Covers (11*m) (b+20*r m) (e+lag m) (bands m S T) := by
  obtain ⟨s,hc,hh⟩ := h
  refine ⟨band_good s t,cost_next hc,?_⟩
  have v := band_size (S:=S) t
  have p := many 11 m
  unfold lag
  omega

theorem midcost {m b : Nat} (hc : Cost m b) {x : Nat} (hx : x ≤ m) :
    4*r x + 15*r (m-x) ≤ 4*b + 7*r m := by
  have hh := hc x hx
  have a1 := mono (show m-x ≤ m by omega)
  omega

theorem inside {m b e n : Nat} {S T : List Nat}
    (h : Covers m b e S) (t : Good T (9*m)) (te : T.length = r (9*m))
    (lo : m ≤ n) (hn : n ≤ 11*m) :
    4*r n ≤ 15*(pre (bands m S T) n).length + 15*(e+lag m) := by
  obtain ⟨s,hc,hh⟩ := h
  have H := band_good s t
  have B := cost_min hc
  have len := band_size (S:=S) t
  have D : 9*r m ≤ T.length+lag m := by unfold lag; omega
  have H6 := part H (show 11*m=6*m+5*m by omega)
  have c5 := many 5 m
  have first : S.length+r m ≤ (pre (bands m S T) (3*m)).length + lag m := by
    rw [hole s (by omega) (by omega)]
    omega
  by_cases l : n ≤ 3*m
  · have A := part (clip H (3*m)) (show 3*m=n+(3*m-n) by omega)
    have eq : pre (pre (bands m S T) (3*m)) n = pre (bands m S T) n := by
      simp only [pre,List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases h1 : x < n
      · simp [h1,show x < 3*m by omega]
      · simp [h1]
    rw [eq] at A
    by_cases l0 : n ≤ 2*m
    · have r1 := cap l0
      have hS : S.length ≤ (pre (bands m S T) n).length := by
        apply s.1.length_le_of_subset
        intro x hx
        exact List.mem_filter.mpr ⟨List.mem_append.mpr (.inl hx),
          decide_eq_true (by have := s.2.1 x hx; omega)⟩
      omega
    · let x := n-2*m
      have j := midcost hc (show x ≤ m by unfold x; omega)
      have v := sn (show n ≤ 2*m+x by unfold x; omega)
      rw [show 3*m-n=m-x by unfold x; omega] at A
      omega
  by_cases l6 : n ≤ 6*m
  · rw [hole s (by omega) l6]
    have v := cap l6
    omega
  have endc := part H (show 11*m=n+(11*m-n) by omega)
  by_cases l7 : n ≤ 7*m
  · let x := n-6*m
    have j := midcost hc (show x ≤ m by unfold x; omega)
    have v := sn (show n ≤ 6*m+x by unfold x; omega)
    have u := sn (show 11*m-n ≤ 4*m+(m-x) by unfold x; omega)
    omega
  by_cases l8 : n ≤ 8*m
  · have v := cap l8
    have u := cap (show 11*m-n ≤ 4*m by omega)
    omega
  have v := cap hn
  have u := cap (show 11*m-n ≤ 3*m by omega)
  omega
end TwoBands
