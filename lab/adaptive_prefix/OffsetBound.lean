import Offsets

/-!
From the moving-window slope and the two defect bounds to a single
offset that works for both starts in every one of the 17 cells.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PrefixPacking

def Low (M R U : Nat) (C : Nat → Nat) (i : Nat) : Prop :=
  ∃ x, 0 < x ∧ i+x ≤ 18*M ∧ M*U ≤ 1000*R*x ∧
    2*M*C (i+x) < 2*M*C i + R*x

def Window (M R U D Q : Nat) (C : Nat → Nat) : Prop :=
  C 0 = 0 ∧ C (18*M)+D=18*R ∧
  ∀ i x : Nat, i+x ≤ 18*M →
    100000*M*C (i+x) ≤ 100000*M*C i + 100000*(R+Q*U)*x + M*U

theorem charge_total (M R U D Q : Nat) (C : Nat → Nat)
    (win : Window M R U D Q C) :
    49000*R*badCount (Low M R U C) (18*M) ≤
      (100000*D+1800000*(Q*U)+U)*M := by
  obtain ⟨h0,ht,hs⟩ := win
  let L := fun i => 100000*M*C i
  have slope : ∀ j i : Nat, j ≤ i → i ≤ 18*M →
      L i + 100000*(R+Q*U)*j ≤ L j + 100000*(R+Q*U)*i + M*U := by
    intro j i hj hi
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hj
    have h := hs j x hi
    unfold L
    rw [Nat.mul_add (100000*(R+Q*U)) j x]
    omega
  have witness : ∀ i : Nat, i < 18*M → Low M R U C i →
      ∃ k : Nat, i < k ∧ k ≤ 18*M ∧ M*U + 1000*R*i ≤ 1000*R*k ∧
        L k + 50000*R*i ≤ L i + 50000*R*k := by
    intro i _ hp
    obtain ⟨x,hx,hix,hw,hn⟩ := hp
    refine ⟨i+x,by omega,hix,?_,?_⟩
    · rw [Nat.mul_add (1000*R) i x]
      omega
    · unfold L
      rw [Nat.mul_add (50000*R) i x]
      simp only [Nat.mul_assoc] at hn ⊢
      omega
  have v := scaled (18*M) R (Q*U) (M*U) L (Low M R U C) slope witness
  unfold L at v
  rw [h0,Nat.mul_zero,Nat.zero_add] at v
  have e := congrArg (fun t => M*t) ht
  change M*(C (18*M)+D) = M*(18*R) at e
  rw [Nat.mul_add, Nat.mul_left_comm M 18] at e
  rw [Nat.mul_comm M R,Nat.mul_comm M D] at e
  rw [Nat.mul_assoc 100000 (R+Q*U) (18*M), Nat.mul_left_comm (R+Q*U) 18,
      Nat.add_mul, Nat.mul_comm M U,Nat.mul_assoc 100000 M (C (18*M))] at v
  simp only [Nat.add_mul,Nat.mul_assoc 100000 D,Nat.mul_assoc 1800000 (Q*U)]
  omega

theorem charge_small (M R U D Q : Nat) (C : Nat → Nat)
    (hm : 0 < M) (hr : 0 < R) (hq : 0 < Q)
    (hu : 1000000000000*Q*Q*U ≤ R)
    (hd : 1000000000000*Q*Q*D ≤ 24*R)
    (win : Window M R U D Q C) :
    68000*Q*badCount (Low M R U C) (18*M) < M := by
  have hD := Nat.mul_le_mul_right (Q*D) (show 1 ≤ Q by omega)
  have hU := Nat.mul_le_mul_right (Q*U) (show 1 ≤ Q by omega)
  let b := 100000*D+1800000*(Q*U)+U
  have h : 68000*Q*b < 49000*R := by
    unfold b
    simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm Q 100000 D,
      Nat.mul_left_comm Q 1800000 (Q*U)] at hd hu ⊢
    omega
  have u := Nat.mul_le_mul_left (68000*Q) (charge_total M R U D Q C win)
  have v := Nat.mul_lt_mul_of_pos_right h hm
  change 68000*Q * (49000*R*badCount (Low M R U C) (18*M)) ≤ 68000*Q*(b*M) at u
  rw [Nat.mul_left_comm (68000*Q) (49000*R),← Nat.mul_assoc (68000*Q) b M] at u
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt u v)

theorem joint_starts (M R U D Q : Nat) (C Cstar : Nat → Nat)
    (hm : 0 < M) (hr : 0 < R) (hq : 0 < Q)
    (hu : 1000000000000*Q*Q*U ≤ R)
    (hd : 1000000000000*Q*Q*D ≤ 24*R)
    (fw : Window M R U D Q C) (bw : Window M R U D Q Cstar) :
    ∃ t, 2000*Q*t ≤ M ∧ ∀ q : Nat, q < 17 →
      cellStart M q t ≤ 10*M ∧
      ¬orient (Low M R U C) (Low M R U Cstar) q (cellStart M q t) ∧
      ¬orient (Low M R U C) (Low M R U Cstar) q (cellStart M q t + 4*M) := by
  exact common_offset _ _ M Q hm hq (charge_small M R U D Q C hm hr hq hu hd fw)
    (charge_small M R U D Q Cstar hm hr hq hu hd bw)

#print axioms charge_total
#print axioms charge_small
#print axioms joint_starts
end PrefixPacking
