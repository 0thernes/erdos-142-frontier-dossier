import GapFamily
import Attain

/-! Extend an arbitrary admissible finite prescription by complete dyadic blocks.
The cut need not be a shell boundary. -/
namespace Seed
open ShortBlocks ScaleGrowth
set_option maxHeartbeats 3000000

def Admissible (k H : Nat) (s : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a+(k-1)*d < H →
    (∀ i : Nat, i < k → s (a+i*d) = true) → False

def join (H : Nat) (s p : Nat → Bool) (x : Nat) : Bool :=
  if x < H then s x else if x < 2*H then false else p x

def LateGaps (n H : Nat) (f : Nat → Bool) : Prop :=
  ∀ j x : Nat, H ≤ width n (2^j) → width n (2^j) ≤ x →
    x < 2*n*2^j → f x = false

theorem late {n H : Nat} {s p : Nat → Bool} (hp : SameGaps n p) :
    LateGaps n H (join H s p) := by
  intro j x h l u
  rw [join, ite_eq_right (by omega), hp j x l u]
  simp

/-- The last occupied shell supplies the gap, even when the step jumps the first gap. -/
theorem join_free {k n H : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n)
    (hc : 2*(n+2) ≤ (k-1)*(n-2)) {s p : Nat → Bool}
    (hs : Admissible k H s) (hp : Free k p) (hg : SameGaps n p)
    (hH : n+2 ≤ 2*H) : Free k (join H s p) := by
  intro a d hd hit
  let b := a+(k-1)*d
  have endpt := hit (k-1) (by omega)
  change join H s p b = true at endpt
  by_cases early : b < H
  · apply hs a d hd early
    intro i hi
    have l : a+i*d ≤ b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : i ≤ k-1)) a
    simpa only [join, ite_eq_left (show a+i*d < H by omega)] using hit i hi
  have large : 2*H ≤ b := by
    rw [join, ite_eq_right early] at endpt
    split at endpt
    · contradiction
    · omega
  by_cases tail : 2*H ≤ a
  · apply hp a d hd
    intro i hi
    have u : 2*H ≤ a+i*d := by omega
    simpa only [join, ite_eq_right (show ¬a+i*d < H by omega),
      ite_eq_right (show ¬a+i*d < 2*H by omega)] using hit i hi
  have first : a < H := by
    have ha : join H s p a = true := by simpa using hit 0 (by omega)
    rw [join, ite_eq_left (Nat.lt_of_not_ge tail)] at ha
    split at ha
    · assumption
    · contradiction
  let j := (b/(n+2)).log2
  let w := 2^j
  let B := width n w
  obtain ⟨lo,hi⟩ : B ≤ b ∧ b < 2*B := locate (by omega : n+2 ≤ b)
  have step : d ≤ (n-2)*w := by
    have e := Nat.mul_le_mul_right w hc
    rw [Nat.mul_assoc, Nat.mul_assoc (k-1)] at e
    change 2*B ≤ (k-1)*((n-2)*w) at e
    exact Nat.le_of_mul_le_mul_left (show (k-1)*d ≤ (k-1)*((n-2)*w) by
      unfold b at hi
      omega) (by omega)
  have edge : B + (n-2)*w = 2*n*w := (geom hn).2.2
  have stay (i : Nat) (hi' : i < k) : a+i*d < B := by
    induction i with
    | zero => simp only [Nat.zero_mul,Nat.add_zero]; omega
    | succ i ih =>
      have prev := ih (by omega)
      apply Classical.byContradiction
      intro bad
      have u : a+i.succ*d < 2*n*w := by rw [Nat.succ_mul]; omega
      have vanish := late (H:=H) (s:=s) hg j _ (show H ≤ B by omega)
        (Nat.le_of_not_lt bad) u
      exact Bool.false_ne_true (vanish.symm.trans (hit _ hi'))
  exact Nat.not_lt_of_ge lo (stay (k-1) (by omega))

theorem counts {f g : Nat → Bool} {m : Nat} (h : ∀ i, i < m → f i = g i) :
    count f m = count g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [count, count.eq_2 g, ih (fun i l => h i (by omega)), h m (by omega)]

theorem kept (H : Nat) (s p : Nat → Bool) {m : Nat} (hm : m ≤ H) :
    count (join H s p) m = count s m :=
  counts fun i hi => ite_eq_left (show i < H by omega)

theorem offset {f g : Nat → Bool} {L N : Nat} (same : ∀ x, L ≤ x → f x = g x)
    (hN : L ≤ N) : count f N + count g L = count g N + count f L := by
  have e := cut f L (N-L)
  have d := cut g L (N-L)
  rw [Nat.add_sub_of_le hN] at e d
  have u : count (fun x => f (L+x)) (N-L) = count (fun x => g (L+x)) (N-L) :=
    counts (fun i _ => same (L+i) (by omega))
  omega

theorem after (H : Nat) (s p : Nat → Bool) (x : Nat) (h : 2*H ≤ x) :
    join H s p x = p x := by
  rw [join, ite_eq_right (by omega), ite_eq_right (by omega)]

end Seed
#print axioms Seed.join_free
#print axioms Seed.offset
#print axioms Seed.kept
