import Packing

open Defect142
namespace Rank17

theorem packing4 (n : ℕ) (hn : 0 < n) : rk 3 (4*n+3) ≤ 4 * rk 3 n := by
  rw [show 4*n+3=2*(2*n+1)+1 by omega]
  exact (packing2 _ (by omega)).trans (by have := packing2 n hn; omega)

theorem packing8 (n : ℕ) (hn : 0 < n) : rk 3 (8*n+7) ≤ 8 * rk 3 n := by
  rw [show 8*n+7=2*(4*n+3)+1 by omega]
  exact (packing2 _ (by omega)).trans (by have := packing4 n hn; omega)

theorem packing136 (n : ℕ) (hn : 0 < n) : rk 3 (136*n+143) ≤ 136 * rk 3 n := by
  rw [show 136*n+143=8*(17*n+17)+7 by omega]
  exact (packing8 _ (by omega)).trans (by have := packing17 n hn; omega)

/-- For every multiplier from 136 on we can add a site per block, plus
one, with the same cardinality ceiling. -/
theorem packing_all (n m : ℕ) (hn : 0 < n) (hm : 136 ≤ m) :
    rk 3 (m*(n+1)+1) ≤ m * rk 3 n := by
  let q := (m-136)/17
  let t := (m-136)%17
  let a := t/8
  let b := t%8/4
  let c := t%4
  have e : m=136+q*17+a*8+b*4+c := by unfold a b c t q; omega
  have spare : a+b+c ≤ 6 := by unfold a b c t; omega
  let l := (136*n+143) + q*(17*n+17) + a*(8*n+7) + b*(4*n+3) + c*n
  have len : m*(n+1)+1 ≤ l := by
    calc
      _ = l+(a+b+c) - 6 := by
        have eq : m*(n+1)+1+6 = l+(a+b+c) := by
          rw [e]
          unfold l
          ring
        omega
      _ ≤ _ := by omega
  have step (x y u v : ℕ) (hx : rk 3 x ≤ u) (hy : rk 3 y ≤ v) :
      rk 3 (x+y) ≤ u+v := (rk_subadd 3 x y).trans (Nat.add_le_add hx hy)
  have hq := (rk_blocks 3 (17*n+17) q).trans (Nat.mul_le_mul_left _ (packing17 n hn))
  have ha := (rk_blocks 3 (8*n+7) a).trans (Nat.mul_le_mul_left _ (packing8 n hn))
  have hb := (rk_blocks 3 (4*n+3) b).trans (Nat.mul_le_mul_left _ (packing4 n hn))
  have hc := rk_blocks 3 n c
  have ph := step _ _ _ _ (step _ _ _ _ (step _ _ _ _ (step _ _ _ _
    (packing136 n hn) hq) ha) hb) hc
  refine (rk_mono 3 len).trans (ph.trans ?_)
  conv_rhs => rw [e]
  exact le_of_eq (by ring)

/-- The jump-sensitive ceiling for the actual triple-free interval maximum. -/
theorem square_pair (n : ℕ) (hn : 137 ≤ n) :
    rk 3 (n^2) ≤ min ((n-1) * rk 3 n) (n * rk 3 (n-1)) := by
  apply le_min
  · refine (rk_mono 3 ?_).trans (packing_all n (n-1) (by omega) (by omega))
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,sq]
    omega
  · refine (rk_mono 3 ?_).trans (packing_all (n-1) n (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),sq]
    omega

private def y (i : ℕ) : ℕ :=
  [0,0,1,1,3,3,4,4,7,8,8,9,13,14,14,16,16,17].getD i 0

private theorem ydata :
    (∀ i j : Fin 18, i ≤ j → y i ≤ y j) ∧
    (∀ i j k : Fin 18, i < j → j < k → i.val+k.val=2*j.val →
      y i+y k ≠ 2*y j) := by
  set_option maxRecDepth 8000 in
    set_option maxHeartbeats 1600000 in
      decide +kernel

/-- An explicit separated configuration. Its width shows the threshold in
the greedy selection argument cannot be lengthened by even one. -/
theorem sharp (n : ℕ) (hn : 18 ≤ n) :
    ∃ z : ℕ → ℕ, z 0=0 ∧ z 17=17*n+17 ∧
    (∀ i j, i < j → j ≤ 17 → z i+n ≤ z j) ∧
    ∀ i j k, i < j → j < k → k ≤ 17 → z i+z k ≠ 2*z j := by
  have mon (i j : ℕ) (h : i ≤ j) (u : j ≤ 17) : y i ≤ y j :=
    ydata.1 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  refine ⟨fun i => i*n+y i,by change 0*n+0=0; simp,rfl,?_,?_⟩
  · intro i j hij hj
    change i*n+y i+n ≤ j*n+y j
    have hl := Nat.mul_le_mul_right n hij
    change (i+1)*n ≤ j*n at hl
    rw [Nat.succ_mul] at hl
    have := mon i j hij.le hj
    omega
  · intro i j k hij hjk hk e
    change i*n+y i+(k*n+y k) = 2*(j*n+y j) at e
    have h1 := mon i j hij.le (by omega)
    have h2 := mon j k hjk.le hk
    have h3 : y k ≤ 17 := mon k 17 hk le_rfl
    have gap (a b : ℕ) (h : a < b) : a*n+n ≤ b*n := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right n h
    have eq : i+k=2*j := by
      by_contra! hu
      rcases lt_or_gt_of_ne hu with hl|hl
      · have := gap _ _ hl
        rw [Nat.add_mul,Nat.mul_assoc] at this
        omega
      · have := gap _ _ hl
        rw [Nat.add_mul,Nat.mul_assoc] at this
        omega
    have u := ydata.2 ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ hij hjk eq
    change y i + y k ≠ 2 * y j at u
    have v := congrArg (fun d => d*n) eq
    change (i+k)*n=2*j*n at v
    rw [Nat.add_mul,Nat.mul_assoc] at v
    omega

#print axioms packing4
#print axioms packing8
#print axioms packing136
#print axioms packing_all
#print axioms square_pair
#print axioms sharp
end Rank17

