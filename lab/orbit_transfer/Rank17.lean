import Std

namespace Rank17
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def reserve (k : Nat) : Nat :=
  if 16 ≤ k then 15 else
  (if 8 ≤ k then 7 else 0) + (if k % 8 ≥ 4 then 3 else 0) + (if k % 4 ≥ 2 then 1 else 0)

def ok (x : Nat) (seen : List Nat) : Bool :=
  (List.range (seen.length / 2)).all fun d =>
    x + seen.getD (2*d+1) 0 != 2 * seen.getD d 0

def extend : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | t+1, lo, seen =>
    (List.range (17 - reserve t - lo)).any fun d =>
      ok (lo+d) seen && extend t (lo+d) ((lo+d)::seen)

theorem empty : extend 17 0 [0] = false := by decide +kernel
#print axioms empty

structure Path (x : Nat → Nat) : Prop where
  mono : ∀ i j, i ≤ j → j ≤ 17 → x i ≤ x j
  avoid : ∀ i d, 0 < d → i+2*d ≤ 17 → x i + x (i+2*d) ≠ 2 * x (i+d)

private theorem double {x : Nat → Nat} (h : Path x) (k b : Nat)
    (hk : 0 < k) (lo : ∀ i, i+k ≤ 17 → x i + b ≤ x (i+k)) :
    ∀ i, i+2*k ≤ 17 → x i + (2*b+1) ≤ x (i+2*k) := by
  intro i hi
  have e := h.avoid i k hk hi
  have l := lo i (by omega)
  have r := lo (i+k) (by omega)
  rw [show i+k+k = i+2*k by omega] at r
  omega

private theorem reserved {x : Nat → Nat} (h : Path x) (i t : Nat) (hi : i+t=17) :
    x i + reserve t ≤ x 17 := by
  have b2 := double h 1 0 (by decide) (fun j hj => h.mono j (j+1) (by omega) hj)
  have b4 := double h 2 1 (by decide) b2
  have b8 := double h 4 3 (by decide) b4
  have b16 := double h 8 7 (by decide) b8
  have g (j : Nat) (hj : j ≤ 17) := h.mono j 17 hj (Nat.le_refl _)
  by_cases h16 : 16 ≤ t
  · rw [reserve, ite_eq_left h16]
    exact Nat.le_trans (b16 i (by omega)) (g _ (by omega))
  let a := if 8 ≤ t then 8 else 0
  let b := if t % 8 ≥ 4 then 4 else 0
  let c := if t % 4 ≥ 2 then 2 else 0
  have bound : i + a+b+c ≤ 17 := by unfold a b c; split <;> split <;> split <;> omega
  have h8 : x i + (if 8 ≤ t then 7 else 0) ≤ x (i+a) := by
    unfold a
    split
    · exact b8 i (by omega)
    · exact Nat.le_refl _
  have h4 : x (i+a) + (if t%8 ≥ 4 then 3 else 0) ≤ x (i+a+b) := by
    unfold b at *
    split
    · exact b4 (i+a) (by split at bound <;> omega)
    · exact Nat.le_refl _
  have h2 : x (i+a+b) + (if t%4 ≥ 2 then 1 else 0) ≤ x (i+a+b+c) := by
    unfold c at *
    split
    · exact b2 _ (by split at bound <;> omega)
    · exact Nat.le_refl _
  have e : reserve t = (if 8 ≤ t then 7 else 0)+(if t%8 ≥ 4 then 3 else 0)
      +(if t%4 ≥ 2 then 1 else 0) := by
    rw [reserve, ite_eq_right h16]
  have := g _ bound
  omega

private theorem covers (x : Nat → Nat) (h : Path x) (small : x 17 < 17)
    (t i : Nat) (hi : i+t=17) (seen : List Nat) (hl : seen.length=i+1)
    (hx : ∀ j, j ≤ i → seen.getD j 0 = x (i-j)) :
    extend t (x i) seen = true := by
  induction t generalizing i seen with
  | zero => rfl
  | succ t ih =>
    have lo := h.mono i (i+1) (by omega) (by omega)
    have cap := reserved h (i+1) t (by omega)
    rw [extend, List.any_eq_true]
    refine ⟨x (i+1)-x i, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_of_le lo, Bool.and_eq_true]
    constructor
    · rw [ok,List.all_eq_true]
      intro d hd
      have := List.mem_range.mp hd
      rw [hl] at this
      rw [hx _ (by omega), hx _ (by omega), bne_iff_ne]
      have u := h.avoid (i-(2*d+1)) (d+1) (by omega) (by omega)
      rw [show i-(2*d+1)+2*(d+1)=i+1 by omega,
          show i-(2*d+1)+(d+1)=i-d by omega, Nat.add_comm (x (i-(2*d+1)))] at u
      exact u
    · apply ih (i+1) (by omega) _ (by simp [hl])
      intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        change seen.getD j 0 = x (i+1-(j+1))
        rw [hx j (by omega), Nat.succ_sub_succ_eq_sub]

theorem span {x : Nat → Nat} (h : Path x) (hz : x 0 = 0) : 17 ≤ x 17 := by
  apply Nat.le_of_not_gt
  intro small
  have u := covers x h small 17 0 rfl [0] rfl (by
    intro j hj
    have : j=0 := by omega
    rw [this, Nat.sub_self, hz]
    rfl)
  rw [hz,empty] at u
  contradiction

#print axioms span
end Rank17

