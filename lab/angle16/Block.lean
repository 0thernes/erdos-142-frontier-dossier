/-
Alexander Stephen Donahue • Independent Researcher, Spokane, Washington
Exact restriction to any block of at most r sites.
-/
import Window

set_option autoImplicit false
namespace IntervalColors

/-- Signed mass with all of I present and all of S absent. -/
def mass (A : List Nat → Nat) : List Nat → List Nat → Int
  | [], I => (A I : Int)
  | x :: S, I => mass A S I - mass A S (x :: I)

def neg (p : Poly) : Poly := p.map (fun z => (-z.1, z.2))

def indicator : List Nat → List Nat → Poly
  | [], I => [(1,I)]
  | x :: S, I => indicator S I ++ neg (indicator S (x::I))

variable {A : List Nat → Nat} {r n D : Nat}

private theorem mass_support (h : Positive r n D A) (S I J : List Nat)
    (e : ∀ x, x ∈ I ↔ x ∈ J) : mass A S I = mass A S J := by
  induction S generalizing I J with
  | nil => simp [mass,h.supp I J e]
  | cons x S ih =>
    rw [mass, mass, ih I J e, ih (x::I) (x::J) (by simp [e])]

private theorem row_sub (I : List Nat) (p q : Poly) :
    row A I (p ++ neg q) = row A I p - row A I q := by
  induction p with
  | nil =>
    simp only [List.nil_append, row, Int.zero_sub]
    induction q with
    | nil => simp [neg,row]
    | cons a q ih =>
      obtain ⟨c,J⟩ := a
      change -c * (A (I ++ J) : Int) + row A I (neg q) = -(c * (A (I ++ J) : Int) + row A I q)
      rw [ih]; grind
  | cons a p ih =>
    obtain ⟨c,J⟩ := a
    rw [List.cons_append, row, ih, row]
    omega

private theorem sub_left (p q t : Poly) :
    bilinear A (p ++ neg q) t = bilinear A p t - bilinear A q t := by
  induction t with
  | nil => simp [bilinear]
  | cons a t ih =>
    obtain ⟨c,J⟩ := a
    rw [bilinear, row_sub, ih, bilinear, bilinear]
    grind

private theorem sub_right (p q t : Poly) :
    bilinear A t (p ++ neg q) = bilinear A t p - bilinear A t q := by
  induction p with
  | nil =>
    simp only [List.nil_append, bilinear, Int.zero_sub]
    induction q with
    | nil => simp [neg,bilinear]
    | cons a q ih =>
      obtain ⟨c,J⟩ := a
      change -c * row A J t + bilinear A t (neg q) = -(c * row A J t + bilinear A t q)
      rw [ih]; grind
  | cons a p ih =>
    obtain ⟨c,J⟩ := a
    rw [List.cons_append, bilinear, ih, bilinear]
    omega

theorem indicator_product (h : Positive r n D A) (S I J : List Nat) :
    bilinear A (indicator S I) (indicator S J) = mass A S (J ++ I) := by
  induction S generalizing I J with
  | nil => simp [bilinear, indicator, mass, row]
  | cons x S ih =>
    rw [indicator, indicator, sub_left, sub_right, sub_right, ih, ih, ih, ih, mass]
    have e₁ := mass_support h S (J ++ (x::I)) (x :: (J ++ I)) (by
      intro a; simp only [List.mem_append, List.mem_cons]; grind only)
    have e₂ := mass_support h S ((x::J) ++ (x::I)) (x :: (J ++ I)) (by
      intro a; simp only [List.mem_append, List.mem_cons]; grind only)
    rw [e₁,e₂,List.cons_append]
    omega

private theorem degree (S I : List Nat) (m : Int × List Nat) (hm : m ∈ indicator S I) :
    m.2.length ≤ I.length + S.length ∧ (∀ x ∈ m.2, x ∈ I ∨ x ∈ S) := by
  induction S generalizing m I with
  | nil =>
    simp [indicator] at hm
    subst m
    simp
  | cons x S ih =>
    rw [indicator, List.mem_append] at hm
    rcases hm with left | right
    · obtain ⟨le, hv⟩ := ih I m left
      simp only [List.length_cons,List.mem_cons]
      exact ⟨by omega, fun a ha => by specialize hv a ha; grind only⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp right
      obtain ⟨le, hv⟩ := ih (x::I) z hz
      simp only [List.length_cons,List.mem_cons] at le hv ⊢
      exact ⟨by omega, fun a ha => by specialize hv a ha; grind only⟩

theorem mass_nonneg (h : Positive r n D A) (S I : List Nat)
    (len : I.length + S.length ≤ r) (inside : ∀ x, x ∈ I ∨ x ∈ S → x < n) :
    0 ≤ mass A S I := by
  have sq := h.square (indicator S I) (by
    intro m hm
    obtain ⟨le, hi⟩ := degree S I m hm
    exact ⟨Nat.le_trans le len, fun x hx => inside x (hi x hx)⟩)
  rw [indicator_product h, mass_support h S (I ++ I) I (by simp)] at sq
  exact sq

def Free (I : List Nat) : Prop :=
  ¬ ∃ x y z, x ∈ I ∧ y ∈ I ∧ z ∈ I ∧ x < y ∧ y < z ∧ x+z = 2*y

private theorem forced_zero (h : Positive r n D A) (S I : List Nat)
    {x y z : Nat} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (xy : x < y) (yz : y < z) (zn : z < n) (eq : x+z = 2*y) :
    mass A S I = 0 := by
  induction S generalizing I with
  | nil => simp [mass,h.forbidden I x y z hx hy hz xy yz zn eq]
  | cons a S ih =>
    rw [mass, ih I hx hy hz, ih (a::I) (by simp [hx]) (by simp [hy]) (by simp [hz])]
    rfl

def rest (A : List Nat → Nat) (S I : List Nat) : List Nat → Int
  | [] => 0
  | a::Y => mass A S (a::I) + rest A S I Y

private theorem rest_split (h : Positive r n D A) (S I Y : List Nat) (a : Nat) :
    rest A S I Y = rest A S (a::I) Y + rest A (a::S) I Y := by
  induction Y with
  | nil => rfl
  | cons x Y ih =>
    rw [rest, rest, rest, mass.eq_2, ih,
      mass_support h S (x::a::I) (a::x::I) (by simp [or_left_comm])]
    omega

private theorem partial_block (h : Positive r n D A) (B : List Nat) (k : Nat)
    (cap : ∀ J : List Nat, J.Sublist B → Free J → J.length ≤ k)
    (Y I S : List Nat) (sub : (I.reverse ++ Y).Sublist B)
    (len : I.length + S.length + Y.length ≤ r)
    (ins : ∀ x, x ∈ I ∨ x ∈ S ∨ x ∈ Y → x < n) :
    rest A S I Y + (I.length : Int) * mass A S I ≤ (k : Int) * mass A S I := by
  induction Y generalizing I S with
  | nil =>
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at sub len
    rw [rest,Int.zero_add]
    by_cases free : Free I.reverse
    · have le := cap _ sub free
      rw [List.length_reverse] at le
      exact Int.mul_le_mul_of_nonneg_right (by omega)
        (mass_nonneg h S I len (fun x hx => ins x (by grind only)))
    · unfold Free at free
      obtain ⟨x,y,z,hx,hy,hz,xy,yz,eq⟩ := Classical.byContradiction free
      simp only [List.mem_reverse] at hx hy hz
      rw [forced_zero h S I hx hy hz xy yz (ins z (Or.inl hz)) eq]
      simp
  | cons a Y ih =>
    have sx : ((a::I).reverse ++ Y).Sublist B := by
      simpa [List.reverse_cons,List.append_assoc] using sub
    have sn := ((List.Sublist.cons a (List.Sublist.refl Y)).append_left I.reverse).trans sub
    simp only [List.length_cons] at len
    simp only [List.mem_cons] at ins
    have yes := ih (a::I) S sx (by simp; omega) (by
      intro x hx; simp only [List.mem_cons] at hx; exact ins x (by grind only))
    have no := ih I (a::S) sn (by simp; omega) (by
      intro x hx; simp only [List.mem_cons] at hx; exact ins x (by grind only))
    rw [List.length_cons, Int.natCast_succ] at yes
    rw [mass, Int.mul_sub, Int.mul_sub] at no
    rw [rest, rest_split h S I Y a]
    rw [Int.add_mul, Int.one_mul] at yes
    omega

def blockSum (A : List Nat → Nat) : List Nat → Int
  | [] => 0
  | x::B => (A [x] : Int) + blockSum A B

/-- Transfer any valid cardinality bound on a short block to all
feasible moments. A block may be translated or nonconsecutive. -/
theorem block_bound (h : Positive r n D A) (B : List Nat) (k : Nat)
    (inside : ∀ x ∈ B, x < n) (size : B.length ≤ r)
    (cap : ∀ J : List Nat, J.Sublist B → Free J → J.length ≤ k) :
    blockSum A B ≤ (k : Int) * (D : Int) := by
  have e : ∀ L, rest A [] [] L = blockSum A L := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih => rw [rest,blockSum,ih,mass]
  have cv := partial_block h B k cap B [] [] (by simp) (by simpa using size)
    (by simpa using inside)
  rw [e] at cv
  simpa [mass, h.norm] using cv

private theorem add_blocks (A : List Nat → Nat) (B C : List Nat) :
    blockSum A (B ++ C) = blockSum A B + blockSum A C := by
  induction B with
  | nil => simp [blockSum]
  | cons x B ih =>
    rw [List.cons_append, blockSum, blockSum, ih]
    omega

theorem partition_bound (h : Positive r n D A) (blocks : List (List Nat)) (k : Nat)
    (partition : blocks.flatten = List.range n)
    (size : ∀ B ∈ blocks, B.length ≤ r)
    (cap : ∀ B ∈ blocks, ∀ J : List Nat, J.Sublist B → Free J → J.length ≤ k) :
    (objective n A : Int) ≤ (blocks.length : Int) * k * D := by
  have e : ∀ a, blockSum A (List.range a) = (objective a A : Int) := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [List.range_succ, add_blocks, ih]
      simp [objective,total,blockSum]
  have ins : ∀ B ∈ blocks, ∀ x ∈ B, x < n := by
    intro B hb x hx
    apply List.mem_range.mp
    rw [← partition]
    exact List.mem_flatten.mpr ⟨B,hb,hx⟩
  rw [← e, ← partition]
  clear partition e
  induction blocks with
  | nil => simp [blockSum]
  | cons B Bs ih =>
    have first := block_bound h B k (ins B (by simp)) (size B (by simp)) (cap B (by simp))
    have tailBound := ih (fun C hc => size C (by simp [hc]))
      (fun C hc => cap C (by simp [hc])) (fun C hc => ins C (by simp [hc]))
    rw [List.flatten_cons, add_blocks, List.length_cons, Int.natCast_succ,
      Int.add_mul, Int.one_mul, Int.add_mul]
    omega

end IntervalColors
