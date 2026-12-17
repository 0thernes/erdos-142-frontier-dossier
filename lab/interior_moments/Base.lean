import Half
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Interior
open Triangle

def Fits (k C n h : Nat) : Prop :=
  0 < h ∧ h ≤ rank k n ∧ rank k n ≤ C*h ∧ C*h + rank k n ≤ C*rank k n

noncomputable def score (k n h : Nat) := high
  (fun w => w = 0 ∨ ∃ A, Good k A ∧ count A n = h ∧ wt A n = w) (2*n*n)

noncomputable def moment (k n h : Nat) := 2*n*h - score k n h

variable {k n h : Nat}

theorem cap : Half.Cap k n h (score k n h) := by
  intro A ha he
  unfold score
  exact (highSpec _ (Or.inl rfl) _).2 _ (wtBound A n) (Or.inr ⟨A,ha,he,rfl⟩)

theorem scoreSpec (k n h : Nat) : score k n h = 0 ∨
    ∃ A, Good k A ∧ count A n = h ∧ wt A n = score k n h := by
  exact (highSpec (fun w => w = 0 ∨ ∃ A, Good k A ∧ count A n = h ∧ wt A n = w)
    (Or.inl rfl) (2*n*n)).1

theorem complement (k n h : Nat) : moment k n h + score k n h = 2*n*h := by
  apply Nat.sub_add_cancel
  rcases scoreSpec k n h with z|⟨A,_,he,hw⟩
  · omega
  have b := wtTail A 0 n
  simpa only [Nat.zero_add,wt.eq_1,he,hw] using b

theorem upper (hk : 3 ≤ k) {a q h : Nat} (hle : h ≤ rank k a) :
    rank k a * moment k (a+q) h ≤ a*h*h := by
  have hs : rank k a = h+(rank k a-h) := by omega
  have c := Half.inverse hk hs (cap (n:=a+q))
  have u := complement k (a+q) h
  generalize rank k a = r at *
  generalize r-h = d at *
  rw [hs]
  have v := congrArg (fun x => (h+d)*x) u
  grind

end Interior
