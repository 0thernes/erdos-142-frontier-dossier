/- Two simultaneous cuts on a rounded grid. All indices, interval covers and weights
are checked by Lean. The search procedure is outside the trusted proof. -/
set_option autoImplicit false
namespace MeshCut

structure Laws (r : Nat → Nat) : Prop where
  mono : ∀ a b, a ≤ b → r a ≤ r b
  sub : ∀ a b, r (a+b) ≤ r a + r b
  pack : ∀ a b c, b ≤ a → 2*a+b ≤ c+1 → r a + r b ≤ r c

variable {r : Nat → Nat}

-- Cell 1. Exact intermediate factor 12/7.
set_option maxHeartbeats 2500000 in
private theorem cell1 (hr : Laws r) (x y : Nat)
    (hx : 24 * x ≤ 10 * (x+y)) (hy : 24 * y ≤ 16 * (x+y)) :
    25 * (r x + r y) ≤ 43 * r (x+y) := by
  let N := x+y
  let m := fun a : Nat => (2 * (a * N) + 24) / 48
  let f := fun a => r (m a)
  have cut (t a b : Nat) {d : Nat} (ht : 24 * t ≤ d * N) (e : a+b=d) :
      r t ≤ f a + f b := by
    have he : a * N + b * N = d * N := by rw [← Nat.add_mul, e]
    have hl : t ≤ m a + m b := by unfold m; omega
    exact Nat.le_trans (hr.mono _ _ hl) (hr.sub _ _)
  have pack (a b c : Nat) (hle : b ≤ a) (e : 2*a+b=c) :
      f a + f b ≤ f c := by
    have hb := Nat.mul_le_mul_right N hle
    have he : 2 * (a * N) + b * N = c * N := by rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have h1 : m b ≤ m a := by unfold m; omega
    have h2 : 2 * m a + m b ≤ m c + 1 := by unfold m; omega
    exact hr.pack _ _ _ h1 h2
  have total :=
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 (cut x 0 10 hx (by decide)))
      (Nat.mul_le_mul_left 4 (cut x 1 9 hx (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 5 (cut x 4 6 hx (by decide)))
      (Nat.mul_le_mul_left 14 (cut y 8 8 hy (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (pack 1 1 3 (by decide) (by decide)))
      (pack 3 3 9 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 14 (pack 8 8 24 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 5 (pack 9 6 24 (by decide) (by decide)))
      (Nat.mul_le_mul_left 5 (pack 10 4 24 (by decide) (by decide)))))))
  have hz : f 0 = 0 := by
    have h := pack 0 0 0 (by decide) (by decide)
    omega
  have hn : f 24 = r (x+y) := by
    have e : m 24 = x+y := by unfold m N; omega
    exact congrArg r e
  clear cut pack
  omega

-- Cell 2. Exact intermediate factor 43/25.
set_option maxHeartbeats 2500000 in
private theorem cell2 (hr : Laws r) (x y : Nat)
    (hx : 120 * x ≤ 54 * (x+y)) (hy : 120 * y ≤ 70 * (x+y)) :
    25 * (r x + r y) ≤ 43 * r (x+y) := by
  let N := x+y
  let m := fun a : Nat => (2 * (a * N) + 120) / 240
  let f := fun a => r (m a)
  have cut (t a b : Nat) {d : Nat} (ht : 120 * t ≤ d * N) (e : a+b=d) :
      r t ≤ f a + f b := by
    have he : a * N + b * N = d * N := by rw [← Nat.add_mul, e]
    have hl : t ≤ m a + m b := by unfold m; omega
    exact Nat.le_trans (hr.mono _ _ hl) (hr.sub _ _)
  have pack (a b c : Nat) (hle : b ≤ a) (e : 2*a+b=c) :
      f a + f b ≤ f c := by
    have hb := Nat.mul_le_mul_right N hle
    have he : 2 * (a * N) + b * N = c * N := by rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have h1 : m b ≤ m a := by unfold m; omega
    have h2 : 2 * m a + m b ≤ m c + 1 := by unfold m; omega
    exact hr.pack _ _ _ h1 h2
  have total :=
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 (cut x 6 48 hx (by decide)))
      (Nat.mul_le_mul_left 3 (cut x 9 45 hx (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 7 (cut x 10 44 hx (by decide)))
      (Nat.add_le_add (cut x 12 42 hx (by decide))
      (Nat.mul_le_mul_left 7 (cut x 13 41 hx (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (cut x 14 40 hx (by decide))
      (Nat.mul_le_mul_left 6 (cut y 24 46 hy (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 6 (cut y 28 42 hy (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 6 (cut y 30 40 hy (by decide)))
      (Nat.mul_le_mul_left 7 (cut y 32 38 hy (by decide)))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (pack 6 6 18 (by decide) (by decide)))
      (Nat.mul_le_mul_left 7 (pack 13 10 36 (by decide) (by decide))))
      (Nat.add_le_add (pack 14 12 40 (by decide) (by decide))
      (Nat.add_le_add (Nat.mul_le_mul_left 3 (pack 18 9 45 (by decide) (by decide)))
      (Nat.mul_le_mul_left 4 (pack 40 40 120 (by decide) (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 (pack 41 38 120 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 7 (pack 42 36 120 (by decide) (by decide)))
      (Nat.mul_le_mul_left 7 (pack 44 32 120 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 6 (pack 45 30 120 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 6 (pack 46 28 120 (by decide) (by decide)))
      (Nat.mul_le_mul_left 6 (pack 48 24 120 (by decide) (by decide))))))))
  have hz : f 0 = 0 := by
    have h := pack 0 0 0 (by decide) (by decide)
    omega
  have hn : f 120 = r (x+y) := by
    have e : m 120 = x+y := by unfold m N; omega
    exact congrArg r e
  clear cut pack
  omega

-- Cell 3. Exact intermediate factor 141/82.
set_option maxHeartbeats 2500000 in
private theorem cell3 (hr : Laws r) (x y : Nat)
    (hx : 120 * x ≤ 57 * (x+y)) (hy : 120 * y ≤ 66 * (x+y)) :
    25 * (r x + r y) ≤ 43 * r (x+y) := by
  let N := x+y
  let m := fun a : Nat => (2 * (a * N) + 120) / 240
  let f := fun a => r (m a)
  have cut (t a b : Nat) {d : Nat} (ht : 120 * t ≤ d * N) (e : a+b=d) :
      r t ≤ f a + f b := by
    have he : a * N + b * N = d * N := by rw [← Nat.add_mul, e]
    have hl : t ≤ m a + m b := by unfold m; omega
    exact Nat.le_trans (hr.mono _ _ hl) (hr.sub _ _)
  have pack (a b c : Nat) (hle : b ≤ a) (e : 2*a+b=c) :
      f a + f b ≤ f c := by
    have hb := Nat.mul_le_mul_right N hle
    have he : 2 * (a * N) + b * N = c * N := by rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have h1 : m b ≤ m a := by unfold m; omega
    have h2 : 2 * m a + m b ≤ m c + 1 := by unfold m; omega
    exact hr.pack _ _ _ h1 h2
  have total :=
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 (cut x 12 45 hx (by decide)))
      (Nat.mul_le_mul_left 34 (cut x 13 44 hx (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 34 (cut x 14 43 hx (by decide)))
      (Nat.add_le_add (cut x 15 42 hx (by decide))
      (Nat.mul_le_mul_left 10 (cut y 16 50 hy (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 (cut y 20 46 hy (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 5 (cut y 24 42 hy (by decide)))
      (Nat.mul_le_mul_left 10 (cut y 28 38 hy (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 13 (cut y 30 36 hy (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 34 (cut y 32 34 hy (by decide)))
      (Nat.mul_le_mul_left 12 (pack 13 12 38 (by decide) (by decide)))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 (pack 14 13 41 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 6 (pack 14 14 42 (by decide) (by decide)))
      (pack 15 12 42 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 5 (pack 16 16 48 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 22 (pack 41 38 120 (by decide) (by decide)))
      (Nat.mul_le_mul_left 13 (pack 42 36 120 (by decide) (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34 (pack 43 34 120 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 34 (pack 44 32 120 (by decide) (by decide)))
      (Nat.mul_le_mul_left 13 (pack 45 30 120 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 10 (pack 46 28 120 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 5 (pack 48 24 120 (by decide) (by decide)))
      (Nat.mul_le_mul_left 10 (pack 50 20 120 (by decide) (by decide))))))))
  have hz : f 0 = 0 := by
    have h := pack 0 0 0 (by decide) (by decide)
    omega
  have hn : f 120 = r (x+y) := by
    have e : m 120 = x+y := by unfold m N; omega
    exact congrArg r e
  clear cut pack
  omega

-- Cell 4. Exact intermediate factor 151/88.
set_option maxHeartbeats 2500000 in
private theorem cell4 (hr : Laws r) (x y : Nat)
    (hx : 198 * x ≤ 97 * (x+y)) (hy : 198 * y ≤ 104 * (x+y)) :
    25 * (r x + r y) ≤ 43 * r (x+y) := by
  let N := x+y
  let m := fun a : Nat => (2 * (a * N) + 198) / 396
  let f := fun a => r (m a)
  have cut (t a b : Nat) {d : Nat} (ht : 198 * t ≤ d * N) (e : a+b=d) :
      r t ≤ f a + f b := by
    have he : a * N + b * N = d * N := by rw [← Nat.add_mul, e]
    have hl : t ≤ m a + m b := by unfold m; omega
    exact Nat.le_trans (hr.mono _ _ hl) (hr.sub _ _)
  have pack (a b c : Nat) (hle : b ≤ a) (e : 2*a+b=c) :
      f a + f b ≤ f c := by
    have hb := Nat.mul_le_mul_right N hle
    have he : 2 * (a * N) + b * N = c * N := by rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have h1 : m b ≤ m a := by unfold m; omega
    have h2 : 2 * m a + m b ≤ m c + 1 := by unfold m; omega
    exact hr.pack _ _ _ h1 h2
  have total :=
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (cut x 22 75 hx (by decide)))
      (Nat.mul_le_mul_left 20 (cut x 23 74 hx (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 48 (cut x 24 73 hx (by decide)))
      (Nat.mul_le_mul_left 12 (cut y 24 80 hy (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 (cut y 38 66 hy (by decide)))
      (Nat.mul_le_mul_left 20 (cut y 48 56 hy (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 20 (cut y 50 54 hy (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 24 (cut y 52 52 hy (by decide)))
      (Nat.mul_le_mul_left 10 (pack 22 22 66 (by decide) (by decide)))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (pack 24 23 71 (by decide) (by decide)))
      (Nat.mul_le_mul_left 20 (pack 24 24 72 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 11 (pack 66 66 198 (by decide) (by decide)))
      (Nat.mul_le_mul_left 20 (pack 71 56 198 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (pack 72 54 198 (by decide) (by decide)))
      (Nat.mul_le_mul_left 48 (pack 73 52 198 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 20 (pack 74 50 198 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 20 (pack 75 48 198 (by decide) (by decide)))
      (Nat.mul_le_mul_left 12 (pack 80 38 198 (by decide) (by decide))))))))
  have hz : f 0 = 0 := by
    have h := pack 0 0 0 (by decide) (by decide)
    omega
  have hn : f 198 = r (x+y) := by
    have e : m 198 = x+y := by unfold m N; omega
    exact congrArg r e
  clear cut pack
  omega

-- Cell 5. Exact intermediate factor 893/520.
set_option maxHeartbeats 2500000 in
private theorem cell5 (hr : Laws r) (x y : Nat)
    (hx : 396 * x ≤ 197 * (x+y)) (hy : 396 * y ≤ 202 * (x+y)) :
    25 * (r x + r y) ≤ 43 * r (x+y) := by
  let N := x+y
  let m := fun a : Nat => (2 * (a * N) + 396) / 792
  let f := fun a => r (m a)
  have cut (t a b : Nat) {d : Nat} (ht : 396 * t ≤ d * N) (e : a+b=d) :
      r t ≤ f a + f b := by
    have he : a * N + b * N = d * N := by rw [← Nat.add_mul, e]
    have hl : t ≤ m a + m b := by unfold m; omega
    exact Nat.le_trans (hr.mono _ _ hl) (hr.sub _ _)
  have pack (a b c : Nat) (hle : b ≤ a) (e : 2*a+b=c) :
      f a + f b ≤ f c := by
    have hb := Nat.mul_le_mul_right N hle
    have he : 2 * (a * N) + b * N = c * N := by rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have h1 : m b ≤ m a := by unfold m; omega
    have h2 : 2 * m a + m b ≤ m c + 1 := by unfold m; omega
    exact hr.pack _ _ _ h1 h2
  have total :=
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 (cut x 34 163 hx (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 32 (cut x 35 162 hx (by decide)))
      (Nat.mul_le_mul_left 44 (cut x 38 159 hx (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 28 (cut x 43 154 hx (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 44 (cut x 44 153 hx (by decide)))
      (Nat.mul_le_mul_left 40 (cut x 46 151 hx (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 56 (cut x 47 150 hx (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 80 (cut x 48 149 hx (by decide)))
      (Nat.mul_le_mul_left 80 (cut x 51 146 hx (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 56 (cut x 52 145 hx (by decide)))
      (Nat.mul_le_mul_left 4 (cut y 43 159 hy (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 32 (cut y 44 158 hy (by decide)))
      (Nat.mul_le_mul_left 32 (cut y 45 157 hy (by decide)))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 (cut y 70 132 hy (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 32 (cut y 72 130 hy (by decide)))
      (Nat.mul_le_mul_left 48 (cut y 78 124 hy (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 32 (cut y 80 122 hy (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 32 (cut y 82 120 hy (by decide)))
      (Nat.mul_le_mul_left 28 (cut y 88 114 hy (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 (cut y 90 112 hy (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 40 (cut y 94 108 hy (by decide)))
      (Nat.mul_le_mul_left 56 (cut y 96 106 hy (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 (cut y 98 104 hy (by decide)))
      (Nat.mul_le_mul_left 38 (pack 44 44 132 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 32 (pack 45 43 133 (by decide) (by decide)))
      (Nat.mul_le_mul_left 20 (pack 46 46 138 (by decide) (by decide))))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 (pack 47 47 141 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 40 (pack 48 48 144 (by decide) (by decide)))
      (Nat.mul_le_mul_left 48 (pack 51 34 136 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 32 (pack 51 35 137 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 12 (pack 52 34 138 (by decide) (by decide)))
      (Nat.mul_le_mul_left 44 (pack 52 38 142 (by decide) (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 49 (pack 132 132 396 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 32 (pack 133 130 396 (by decide) (by decide)))
      (Nat.mul_le_mul_left 48 (pack 136 124 396 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 (pack 137 122 396 (by decide) (by decide)))
      (Nat.mul_le_mul_left 32 (pack 138 120 396 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 28 (pack 141 114 396 (by decide) (by decide)))
      (Nat.mul_le_mul_left 44 (pack 142 112 396 (by decide) (by decide)))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 (pack 144 108 396 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 56 (pack 145 106 396 (by decide) (by decide)))
      (Nat.mul_le_mul_left 80 (pack 146 104 396 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 80 (pack 149 98 396 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 56 (pack 150 96 396 (by decide) (by decide)))
      (Nat.mul_le_mul_left 40 (pack 151 94 396 (by decide) (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 (pack 153 90 396 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 28 (pack 154 88 396 (by decide) (by decide)))
      (Nat.mul_le_mul_left 32 (pack 157 82 396 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 (pack 158 80 396 (by decide) (by decide)))
      (Nat.mul_le_mul_left 48 (pack 159 78 396 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 32 (pack 162 72 396 (by decide) (by decide)))
      (Nat.mul_le_mul_left 60 (pack 163 70 396 (by decide) (by decide)))))))))
  have hz : f 0 = 0 := by
    have h := pack 0 0 0 (by decide) (by decide)
    omega
  have hn : f 396 = r (x+y) := by
    have e : m 396 = x+y := by unfold m N; omega
    exact congrArg r e
  clear cut pack
  omega

-- Cell 6. Exact intermediate factor 55/32.
set_option maxHeartbeats 2500000 in
private theorem cell6 (hr : Laws r) (x y : Nat)
    (hx : 162 * x ≤ 81 * (x+y)) (hy : 162 * y ≤ 82 * (x+y)) :
    25 * (r x + r y) ≤ 43 * r (x+y) := by
  let N := x+y
  let m := fun a : Nat => (2 * (a * N) + 162) / 324
  let f := fun a => r (m a)
  have cut (t a b : Nat) {d : Nat} (ht : 162 * t ≤ d * N) (e : a+b=d) :
      r t ≤ f a + f b := by
    have he : a * N + b * N = d * N := by rw [← Nat.add_mul, e]
    have hl : t ≤ m a + m b := by unfold m; omega
    exact Nat.le_trans (hr.mono _ _ hl) (hr.sub _ _)
  have pack (a b c : Nat) (hle : b ≤ a) (e : 2*a+b=c) :
      f a + f b ≤ f c := by
    have hb := Nat.mul_le_mul_right N hle
    have he : 2 * (a * N) + b * N = c * N := by rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have h1 : m b ≤ m a := by unfold m; omega
    have h2 : 2 * m a + m b ≤ m c + 1 := by unfold m; omega
    exact hr.pack _ _ _ h1 h2
  have total :=
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut x 14 67 hx (by decide)))
      (Nat.mul_le_mul_left 8 (cut x 18 63 hx (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut x 19 62 hx (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut x 22 59 hx (by decide)))
      (Nat.mul_le_mul_left 4 (cut y 18 64 hy (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut y 28 54 hy (by decide)))
      (Nat.mul_le_mul_left 4 (cut y 34 48 hy (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut y 36 46 hy (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut y 38 44 hy (by decide)))
      (Nat.mul_le_mul_left 6 (pack 18 18 54 (by decide) (by decide)))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (pack 19 19 57 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 22 14 58 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 7 (pack 54 54 162 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 4 (pack 57 48 162 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 58 46 162 (by decide) (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 59 44 162 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 62 38 162 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 63 36 162 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 4 (pack 64 34 162 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 67 28 162 (by decide) (by decide))))))))
  have hz : f 0 = 0 := by
    have h := pack 0 0 0 (by decide) (by decide)
    omega
  have hn : f 162 = r (x+y) := by
    have e : m 162 = x+y := by unfold m N; omega
    exact congrArg r e
  clear cut pack
  omega

private theorem ordered (hr : Laws r) (x y : Nat) (h : x ≤ y) :
    25 * (r x + r y) ≤ 43 * r (x+y) := by
  by_cases short : 3*x ≤ x+y
  · have h1 := hr.pack x x (x+y) (Nat.le_refl x) (by omega)
    have h2 := hr.mono y (x+y) (by omega)
    omega
  by_cases h0 : 24 * x ≤ 10 * (x+y)
  · exact cell1 hr x y h0 (by omega)
  by_cases h1 : 120 * x ≤ 54 * (x+y)
  · exact cell2 hr x y h1 (by omega)
  by_cases h2 : 120 * x ≤ 57 * (x+y)
  · exact cell3 hr x y h2 (by omega)
  by_cases h3 : 198 * x ≤ 97 * (x+y)
  · exact cell4 hr x y h3 (by omega)
  by_cases h4 : 396 * x ≤ 197 * (x+y)
  · exact cell5 hr x y h4 (by omega)
  exact cell6 hr x y (by omega) (by omega)

theorem cut (hr : Laws r) (x y : Nat) :
    25 * (r x + r y) ≤ 43 * r (x+y) := by
  by_cases h : x ≤ y
  · exact ordered hr x y h
  · have ht := ordered hr y x (by omega)
    rw [Nat.add_comm x y, Nat.add_comm (r x) (r y)]
    exact ht

#print axioms cut
end MeshCut
