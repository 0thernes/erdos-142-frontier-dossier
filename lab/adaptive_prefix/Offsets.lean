import Packing

/-!
A common offset for seventeen forward/reverse cells, each tested twice.
The input is the number of bad starts in each of the two orientations.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace PrefixPacking

open Classical in
noncomputable def sites (P : Nat → Prop) (n : Nat) :=
  (List.range n).filter (fun i => decide (P i))

theorem length_sites (P : Nat → Prop) (n : Nat) :
    (sites P n).length = badCount P n := by
  classical
  induction n with
  | zero => simp [sites, badCount]
  | succ n ih =>
    unfold sites at *
    rw [List.range_succ, List.filter_append, List.length_append, ih, badCount]
    by_cases h : P n <;> simp [h]

theorem sites_mem {x n : Nat} {P : Nat → Prop} :
    x ∈ sites P n ↔ x < n ∧ P x := by
  simp [sites]

theorem count_inj (P : Nat → Prop) (f : Nat → Nat) (N n : Nat)
    (hf : ∀ t, t < N → f t < n)
    (hi : ∀ x y : Nat, x < N → y < N → f x = f y → x = y) :
    badCount (fun t => P (f t)) N ≤ badCount P n := by
  let L := sites (fun t => P (f t)) N
  have hn : L.Nodup := List.nodup_range.sublist (List.filter_sublist ..)
  have hm : (L.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply hn.imp_of_mem
    intro x y hx hy ne e
    exact ne (hi x y (sites_mem.mp hx).1 (sites_mem.mp hy).1 e)
  have hs : L.map f ⊆ sites P n := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact sites_mem.mpr ⟨hf t (sites_mem.mp ht).1,(sites_mem.mp ht).2⟩
  have h := hm.length_le_of_subset hs
  simpa only [List.length_map,L,length_sites] using h

def rejected (tests : List (Nat → Prop)) (i : Nat) : Prop :=
  ∃ p ∈ tests, p i

theorem count_cons (tests : List (Nat → Prop)) (p : Nat → Prop) (n : Nat) :
    badCount (rejected (p::tests)) n ≤ badCount p n + badCount (rejected tests) n := by
  classical
  induction n with
  | zero => simp [badCount]
  | succ n ih =>
    have cases : rejected (p::tests) n → p n ∨ rejected tests n := by
      rintro ⟨q,hq,h⟩
      rcases List.mem_cons.mp hq with rfl|hq
      · exact .inl h
      · exact .inr ⟨q,hq,h⟩
    simp only [badCount]
    split <;> split <;> split <;> first | omega | exact False.elim (by
      have := cases (by assumption)
      rcases this with h|h <;> contradiction)

theorem total_charge (tests : List (Nat → Prop)) (a b n : Nat)
    (h : ∀ p ∈ tests, a * badCount p n ≤ b) :
    a * badCount (rejected tests) n ≤ tests.length*b := by
  induction tests with
  | nil =>
    have z : (sites (rejected []) n).length = 0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨p,hp,_⟩ := (sites_mem.mp hx).2
      simp at hp
    rw [← length_sites,z]
    simp
  | cons p tests ih =>
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    have hp := h p (by simp)
    have hsum := Nat.mul_le_mul_left a (count_cons tests p n)
    rw [Nat.mul_add] at hsum
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem one_safe (tests : List (Nat → Prop)) (a b n : Nat)
    (h : ∀ p ∈ tests, a * badCount p n ≤ b)
    (spare : tests.length*b < a*n) :
    ∃ t, t < n ∧ ∀ p ∈ tests, ¬p t := by
  classical
  have bound := total_charge tests a b n h
  have less : badCount (rejected tests) n < n := by
    by_cases hh : n ≤ badCount (rejected tests) n
    · have := Nat.mul_le_mul_left a hh
      omega
    omega
  let P := rejected tests
  have missing : ∃ t, t < n ∧ ¬P t := by
    apply Classical.byContradiction
    intro hnone
    have hs : List.range n ⊆ sites P n := by
      intro i hi
      have hlt := List.mem_range.mp hi
      exact sites_mem.mpr ⟨hlt,Classical.byContradiction (fun he => hnone ⟨i,hlt,he⟩)⟩
    have hlen := List.nodup_range.length_le_of_subset hs
    rw [List.length_range,length_sites] at hlen
    unfold P at hlen
    omega
  obtain ⟨t,ht,good⟩ := missing
  exact ⟨t,ht,fun p hp he => good ⟨p,hp,he⟩⟩

def cellStart (M q t : Nat) :=
  if q < 9 then t+q*M else 18*M-t-(q+1)*M

def orient (F B : Nat → Prop) (q : Nat) := if q < 9 then F else B

theorem cell_range {M q t : Nat} (hq : q < 17) (ht : t ≤ M) :
    cellStart M q t ≤ 10*M := by
  unfold cellStart
  split
  · have := Nat.mul_le_mul_right M (show q ≤ 8 by omega)
    omega
  · have := Nat.mul_le_mul_right M (show 10 ≤ q+1 by omega)
    omega

theorem cell_inj {M q x y : Nat} (hq : q < 17) (hx : x ≤ M) (hy : y ≤ M)
    (he : cellStart M q x = cellStart M q y) : x=y := by
  have := Nat.mul_le_mul_right M (show q+1 ≤ 17 by omega)
  unfold cellStart at he
  split at he <;> omega

def test (F B : Nat → Prop) (M u q t : Nat) :=
  orient F B q (cellStart M q t + u)

def battery (F B : Nat → Prop) (M : Nat) :=
  (List.range 17).map (test F B M 0) ++ (List.range 17).map (test F B M (4*M))

theorem common_offset (F B : Nat → Prop) (M Q : Nat) (hm : 0 < M) (hq : 0 < Q)
    (hf : 68000*Q*badCount F (18*M) < M)
    (hb : 68000*Q*badCount B (18*M) < M) :
    ∃ t, 2000*Q*t ≤ M ∧ ∀ q : Nat, q < 17 →
      cellStart M q t ≤ 10*M ∧
      ¬orient F B q (cellStart M q t) ∧ ¬orient F B q (cellStart M q t + 4*M) := by
  let N := M/(2000*Q)+1
  have small : ∀ t, t < N → t ≤ M := by
    intro t ht
    have := Nat.div_le_self M (2000*Q)
    unfold N at ht
    omega
  have charge : ∀ q u : Nat, q < 17 → u ≤ 4*M →
      68000*Q * badCount (test F B M u q) N ≤ M-1 := by
    intro q u hq hu
    have inj := count_inj (orient F B q) (fun x => cellStart M q x + u) N (18*M)
      (by intro t ht; have := cell_range hq (small t ht); omega)
      (by intro x y hx hy he; exact cell_inj hq (small x hx) (small y hy) (Nat.add_right_cancel he))
    have h := Nat.mul_le_mul_left (68000*Q) inj
    change 68000*Q * badCount (test F B M u q) N ≤ 68000*Q * badCount (orient F B q) (18*M) at h
    unfold orient at h
    split at h <;> omega
  have full : ∀ p ∈ battery F B M, 68000*Q*badCount p N ≤ M-1 := by
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact charge q 0 (List.mem_range.mp hq) (by omega)
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact charge q (4*M) (List.mem_range.mp hq) (by omega)
  have spare : (battery F B M).length*(M-1) < 68000*Q*N := by
    have h : M < (2000*Q)*N := by
      have h1 := Nat.mod_lt M (show 0 < 2000*Q by omega)
      have h2 := Nat.mod_add_div M (2000*Q)
      unfold N
      rw [Nat.mul_succ]
      omega
    simp only [battery,List.length_append,List.length_map,List.length_range]
    rw [Nat.mul_assoc] at h
    rw [Nat.mul_assoc]
    omega
  obtain ⟨t,ht,good⟩ := one_safe _ _ _ _ full spare
  have bound : 2000*Q*t ≤ M :=
    Nat.le_trans (Nat.mul_le_mul_left _ (show t ≤ M/(2000*Q) by unfold N at ht; omega))
      (Nat.mul_div_le M (2000*Q))
  refine ⟨t,bound,?_⟩
  intro q hq'
  have qmem := List.mem_range.mpr hq'
  refine ⟨cell_range hq' (small t ht),?_,?_⟩
  · exact good (test F B M 0 q) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q,qmem,rfl⟩)))
  · exact good (test F B M (4*M) q) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q,qmem,rfl⟩)))

#print axioms count_inj
#print axioms one_safe
#print axioms common_offset
end PrefixPacking
