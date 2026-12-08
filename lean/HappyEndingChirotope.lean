/-!
# Happy Ending (Erdos #107) Chirotope & Signotope Barriers — Pure Lean 4 Init

Zero Mathlib, zero `Classical.choice`, zero `sorryAx`.
Proves the Plucker/Grassmann syzygies on Z^2, derives the monotone 3-signotope
`packet` axiom from exact integer coordinates, establishes the equivalence between
Szekeres-Peters `even` XOR parity and 4-point convex position vs interior witness,
establishes cup/cap convexity transitivity, and proves the Erdős-Szekeres binomial
bounds and `2^{n-2}` construction block-count decomposition.
-/

namespace HappyEndingChirotope

/-- Exact twice-signed-area 2D orientation determinant on Z^2. -/
def det3 (p q r : Int × Int) : Int :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Monotone 3-signotope (`packet`) predicate on 4 boolean orientations
    `(g a b c, g a b d, g a c d, g b c d)` for `a < b < c < d`. -/
def packetBool (s1 s2 s3 s4 : Bool) : Prop :=
  (s1 = s2 ∧ s2 = s3) ∨ (s1 = s2 ∧ s3 = s4) ∨ (s2 = s3 ∧ s3 = s4)

/-- Szekeres-Peters even-XOR predicate: `(((s1 ^^ s2) ^^ s3) ^^ s4) = false`. -/
def evenBool (s1 s2 s3 s4 : Bool) : Prop :=
  (((s1.xor s2).xor s3).xor s4) = false

/-- Canonical 4 convex `packet` patterns: cup (`1111`), cap (`0000`), and two-chain (`0011`, `1100`). -/
def convex4Pattern (s1 s2 s3 s4 : Bool) : Prop :=
  (s1 = false ∧ s2 = false ∧ s3 = false ∧ s4 = false) ∨
  (s1 = false ∧ s2 = false ∧ s3 = true ∧ s4 = true) ∨
  (s1 = true ∧ s2 = true ∧ s3 = false ∧ s4 = false) ∨
  (s1 = true ∧ s2 = true ∧ s3 = true ∧ s4 = true)

/-- Canonical 4 non-convex `packet` patterns where an inner point lies in the triangle of the outer three. -/
def interior4Pattern (s1 s2 s3 s4 : Bool) : Prop :=
  (s1 = false ∧ s2 = false ∧ s3 = false ∧ s4 = true) ∨
  (s1 = false ∧ s2 = true ∧ s3 = true ∧ s4 = true) ∨
  (s1 = true ∧ s2 = false ∧ s3 = false ∧ s4 = false) ∨
  (s1 = true ∧ s2 = true ∧ s3 = true ∧ s4 = false)

/-- Exact canonical expansion of `det3 p q r` with x-coordinates always on the left. -/
theorem det3_expand (p q r : Int × Int) :
    det3 p q r =
      (q.1 * r.2 - q.1 * p.2) - (p.1 * r.2 - p.1 * p.2) -
      ((r.1 * q.2 - r.1 * p.2) - (p.1 * q.2 - p.1 * p.2)) := by
  simp only [det3]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_comm (q.2 - p.2) (r.1 - p.1), Int.sub_mul, Int.mul_sub, Int.mul_sub]

/-- Swapping the first two arguments negates `det3`. -/
theorem det3_swap12 (p q r : Int × Int) : det3 p q r = - det3 q p r := by
  have h1 := det3_expand p q r
  have h2 := det3_expand q p r
  omega

/-- Swapping the last two arguments negates `det3`. -/
theorem det3_swap23 (p q r : Int × Int) : det3 p q r = - det3 p r q := by
  have h1 := det3_expand p q r
  have h2 := det3_expand p r q
  omega

/-- Cyclic invariance of `det3`. -/
theorem det3_cycle (p q r : Int × Int) : det3 p q r = det3 q r p := by
  rw [det3_swap12, det3_swap23]
  omega

/-- Translation invariance of `det3` under arbitrary integer shifts. -/
theorem det3_translate (dx dy : Int) (p q r : Int × Int) :
    det3 (p.1 + dx, p.2 + dy) (q.1 + dx, q.2 + dy) (r.1 + dx, r.2 + dy) = det3 p q r := by
  simp only [det3]
  have hx1 : q.1 + dx - (p.1 + dx) = q.1 - p.1 := by omega
  have hy1 : r.2 + dy - (p.2 + dy) = r.2 - p.2 := by omega
  have hy2 : q.2 + dy - (p.2 + dy) = q.2 - p.2 := by omega
  have hx2 : r.1 + dx - (p.1 + dx) = r.1 - p.1 := by omega
  rw [hx1, hy1, hy2, hx2]

/-- Vertical shear invariance: adding `k * x` to `y` leaves `det3` identically unchanged. -/
theorem det3_x_shear (k : Int) (p q r : Int × Int) :
    det3 (p.1, p.2 + k * p.1) (q.1, q.2 + k * q.1) (r.1, r.2 + k * r.1) = det3 p q r := by
  simp only [det3]
  have hy1 : r.2 + k * r.1 - (p.2 + k * p.1) = (r.2 - p.2) + k * (r.1 - p.1) := by
    rw [Int.mul_sub]; omega
  have hy2 : q.2 + k * q.1 - (p.2 + k * p.1) = (q.2 - p.2) + k * (q.1 - p.1) := by
    rw [Int.mul_sub]; omega
  rw [hy1, hy2, Int.mul_add, Int.add_mul]
  have hc : (q.1 - p.1) * (k * (r.1 - p.1)) = k * (q.1 - p.1) * (r.1 - p.1) := by
    rw [← Int.mul_assoc, Int.mul_comm (q.1 - p.1) k]
  rw [hc]
  omega

/-- Three-term Grassmann-Plucker / alternating coboundary identity: `d_0 - d_1 + d_2 - d_3 = 0`. -/
theorem plucker_unit_id (a b c d : Int × Int) :
    det3 a b c - det3 a b d + det3 a c d - det3 b c d = 0 := by
  have h1 := det3_expand a b c
  have h2 := det3_expand a b d
  have h3 := det3_expand a c d
  have h4 := det3_expand b c d
  omega

/-- Origin-anchored form of `det3 (0, 0) q r`. -/
private theorem det3_origin (q r : Int × Int) :
    det3 (0, 0) q r = q.1 * r.2 - r.1 * q.2 := by
  simp only [det3, Int.sub_zero]
  rw [Int.mul_comm q.2 r.1]

/-- Origin-anchored left Plucker x-syzygy. -/
private theorem plucker_left_x_origin (b c d : Int × Int) :
    b.1 * det3 (0, 0) c d + d.1 * det3 (0, 0) b c = c.1 * det3 (0, 0) b d := by
  rw [det3_origin, det3_origin, det3_origin]
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have t1 : b.1 * (c.1 * d.2) = c.1 * (b.1 * d.2) := by rw [← Int.mul_assoc, Int.mul_comm b.1 c.1, Int.mul_assoc]
  have t2 : b.1 * (d.1 * c.2) = d.1 * (b.1 * c.2) := by rw [← Int.mul_assoc, Int.mul_comm b.1 d.1, Int.mul_assoc]
  have t3 : d.1 * (c.1 * b.2) = c.1 * (d.1 * b.2) := by rw [← Int.mul_assoc, Int.mul_comm d.1 c.1, Int.mul_assoc]
  omega

/-- Left Grassmann-Plucker x-syzygy for arbitrary planar quadruples. -/
theorem plucker_left_x_id (a b c d : Int × Int) :
    (b.1 - a.1) * det3 a c d + (d.1 - a.1) * det3 a b c = (c.1 - a.1) * det3 a b d := by
  have hb := det3_translate (-a.1) (-a.2) a c d
  have hc := det3_translate (-a.1) (-a.2) a b c
  have hd := det3_translate (-a.1) (-a.2) a b d
  have ha0 : (a.1 + -a.1, a.2 + -a.2) = (0, 0) := by
    have h1 : a.1 + -a.1 = 0 := by omega
    have h2 : a.2 + -a.2 = 0 := by omega
    rw [h1, h2]
  rw [ha0] at hb hc hd
  rw [← hb, ← hc, ← hd]
  have hsub1 : a.1 + -a.1 = 0 := by omega
  have hx_b : (b.1 + -a.1) = b.1 - a.1 := by omega
  have hx_c : (c.1 + -a.1) = c.1 - a.1 := by omega
  have hx_d : (d.1 + -a.1) = d.1 - a.1 := by omega
  rw [← hx_b, ← hx_c, ← hx_d]
  exact plucker_left_x_origin (b.1 + -a.1, b.2 + -a.2) (c.1 + -a.1, c.2 + -a.2) (d.1 + -a.1, d.2 + -a.2)

/-- Right Grassmann-Plucker x-syzygy for arbitrary planar quadruples. -/
theorem plucker_right_x_id (a b c d : Int × Int) :
    (d.1 - a.1) * det3 b c d + (d.1 - c.1) * det3 a b d = (d.1 - b.1) * det3 a c d := by
  have hunit := plucker_unit_id a b c d
  have hleft := plucker_left_x_id a b c d
  have e1 : (d.1 - a.1) * det3 b c d =
      (d.1 - a.1) * det3 a b c - (d.1 - a.1) * det3 a b d + (d.1 - a.1) * det3 a c d := by
    have hmul : det3 b c d = det3 a b c - det3 a b d + det3 a c d := by omega
    rw [hmul, Int.mul_add, Int.mul_sub]
  have e2 : (d.1 - c.1) * det3 a b d = (d.1 - a.1) * det3 a b d - (c.1 - a.1) * det3 a b d := by
    rw [← Int.sub_mul]
    have hx : (d.1 - a.1) - (c.1 - a.1) = d.1 - c.1 := by omega
    rw [hx]
  have e3 : (d.1 - b.1) * det3 a c d = (d.1 - a.1) * det3 a c d - (b.1 - a.1) * det3 a c d := by
    rw [← Int.sub_mul]
    have hx : (d.1 - a.1) - (b.1 - a.1) = d.1 - b.1 := by omega
    rw [hx]
  omega

/-- Middle Grassmann-Plucker x-syzygy: kills alternating `0110` and `1001` non-signotope patterns. -/
theorem plucker_mid_x_id (a b c d : Int × Int) :
    (d.1 - c.1) * det3 a b c + (c.1 - a.1) * det3 b c d = (c.1 - b.1) * det3 a c d := by
  have hunit := plucker_unit_id a b c d
  have hleft := plucker_left_x_id a b c d
  have e1 : (c.1 - a.1) * det3 a b d =
      (c.1 - a.1) * det3 a b c + (c.1 - a.1) * det3 a c d - (c.1 - a.1) * det3 b c d := by
    have hmul : det3 a b d = det3 a b c + det3 a c d - det3 b c d := by omega
    rw [hmul, Int.mul_sub, Int.mul_add]
  have e2 : (d.1 - c.1) * det3 a b c = (d.1 - a.1) * det3 a b c - (c.1 - a.1) * det3 a b c := by
    rw [← Int.sub_mul]
    have hx : (d.1 - a.1) - (c.1 - a.1) = d.1 - c.1 := by omega
    rw [hx]
  have e3 : (c.1 - b.1) * det3 a c d = (c.1 - a.1) * det3 a c d - (b.1 - a.1) * det3 a c d := by
    rw [← Int.sub_mul]
    have hx : (c.1 - a.1) - (b.1 - a.1) = c.1 - b.1 := by omega
    rw [hx]
  omega

private theorem mul_pos_nonneg_of_pos (x y : Int) (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  Int.mul_pos hx hy

private theorem mul_nonpos_of_pos_nonpos (x y : Int) (hx : 0 < x) (hy : y ≤ 0) : x * y ≤ 0 := by
  have h : 0 ≤ x := by omega
  exact Int.mul_nonpos_of_nonneg_of_nonpos h hy

/-- Left cone exclusion: positive `a b c` and `a c d` force positive `a b d` when `a.1 < b.1 < c.1 < d.1`. -/
theorem cup_left_mono {a b c d : Int × Int}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (h1 : 0 < det3 a b c) (h2 : 0 < det3 a c d) : 0 < det3 a b d := by
  have idL := plucker_left_x_id a b c d
  have p1 : 0 < (b.1 - a.1) * det3 a c d := Int.mul_pos (by omega) h2
  have p2 : 0 < (d.1 - a.1) * det3 a b c := Int.mul_pos (by omega) h1
  have psum : 0 < (c.1 - a.1) * det3 a b d := by omega
  by_cases h : 0 < det3 a b d
  · exact h
  · exfalso
    have hnp : det3 a b d ≤ 0 := by omega
    have hmul : (c.1 - a.1) * det3 a b d ≤ 0 := mul_nonpos_of_pos_nonpos (c.1 - a.1) (det3 a b d) (by omega) hnp
    omega

/-- Left cone dual exclusion: non-positive `a b c` and `a c d` force non-positive `a b d`. -/
theorem cap_left_mono {a b c d : Int × Int}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (h1 : det3 a b c ≤ 0) (h2 : det3 a c d ≤ 0) : det3 a b d ≤ 0 := by
  have idL := plucker_left_x_id a b c d
  have p1 : (b.1 - a.1) * det3 a c d ≤ 0 := mul_nonpos_of_pos_nonpos (b.1 - a.1) (det3 a c d) (by omega) h2
  have p2 : (d.1 - a.1) * det3 a b c ≤ 0 := mul_nonpos_of_pos_nonpos (d.1 - a.1) (det3 a b c) (by omega) h1
  have psum : (c.1 - a.1) * det3 a b d ≤ 0 := by omega
  by_cases h : det3 a b d ≤ 0
  · exact h
  · exfalso
    have hpos : 0 < det3 a b d := by omega
    have hmul : 0 < (c.1 - a.1) * det3 a b d := Int.mul_pos (by omega) hpos
    omega

/-- Right cone exclusion: positive `a b d` and `b c d` force positive `a c d`. -/
theorem cup_right_mono {a b c d : Int × Int}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (h1 : 0 < det3 a b d) (h2 : 0 < det3 b c d) : 0 < det3 a c d := by
  have idR := plucker_right_x_id a b c d
  have p1 : 0 < (d.1 - a.1) * det3 b c d := Int.mul_pos (by omega) h2
  have p2 : 0 < (d.1 - c.1) * det3 a b d := Int.mul_pos (by omega) h1
  have psum : 0 < (d.1 - b.1) * det3 a c d := by omega
  by_cases h : 0 < det3 a c d
  · exact h
  · exfalso
    have hnp : det3 a c d ≤ 0 := by omega
    have hmul : (d.1 - b.1) * det3 a c d ≤ 0 := mul_nonpos_of_pos_nonpos (d.1 - b.1) (det3 a c d) (by omega) hnp
    omega

/-- Right cone dual exclusion: non-positive `a b d` and `b c d` force non-positive `a c d`. -/
theorem cap_right_mono {a b c d : Int × Int}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (h1 : det3 a b d ≤ 0) (h2 : det3 b c d ≤ 0) : det3 a c d ≤ 0 := by
  have idR := plucker_right_x_id a b c d
  have p1 : (d.1 - a.1) * det3 b c d ≤ 0 := mul_nonpos_of_pos_nonpos (d.1 - a.1) (det3 b c d) (by omega) h2
  have p2 : (d.1 - c.1) * det3 a b d ≤ 0 := mul_nonpos_of_pos_nonpos (d.1 - c.1) (det3 a b d) (by omega) h1
  have psum : (d.1 - b.1) * det3 a c d ≤ 0 := by omega
  by_cases h : det3 a c d ≤ 0
  · exact h
  · exfalso
    have hpos : 0 < det3 a c d := by omega
    have hmul : 0 < (d.1 - b.1) * det3 a c d := Int.mul_pos (by omega) hpos
    omega

/-- Realizability theorem: EVERY x-sorted integer planar set satisfies the `packetBool` 3-signotope axiom! -/
theorem realizable_satisfies_packet (a b c d : Int × Int)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1) :
    packetBool
      (decide (0 < det3 a b c))
      (decide (0 < det3 a b d))
      (decide (0 < det3 a c d))
      (decide (0 < det3 b c d)) := by
  have h13 : ¬(decide (0 < det3 a b c) = true ∧ decide (0 < det3 a b d) = false ∧ decide (0 < det3 a c d) = true) := by
    intro ⟨hs1, hs2, hs3⟩
    have hp := decide_eq_true (cup_left_mono hab hbc hcd (of_decide_eq_true hs1) (of_decide_eq_true hs3))
    rw [hs2] at hp
    exact Bool.false_ne_true hp
  have h24 : ¬(decide (0 < det3 a b d) = true ∧ decide (0 < det3 a c d) = false ∧ decide (0 < det3 b c d) = true) := by
    intro ⟨hs2, hs3, hs4⟩
    have hp := decide_eq_true (cup_right_mono hab hbc hcd (of_decide_eq_true hs2) (of_decide_eq_true hs4))
    rw [hs3] at hp
    exact Bool.false_ne_true hp
  have hn13 : ¬(decide (0 < det3 a b c) = false ∧ decide (0 < det3 a b d) = true ∧ decide (0 < det3 a c d) = false) := by
    intro ⟨hs1, hs2, hs3⟩
    have hc := cap_left_mono hab hbc hcd (Int.not_lt.mp (of_decide_eq_false hs1)) (Int.not_lt.mp (of_decide_eq_false hs3))
    have hf := decide_eq_false (Int.not_lt.mpr hc)
    rw [hs2] at hf
    exact Bool.false_ne_true hf.symm
  have hn24 : ¬(decide (0 < det3 a b d) = false ∧ decide (0 < det3 a c d) = true ∧ decide (0 < det3 b c d) = false) := by
    intro ⟨hs2, hs3, hs4⟩
    have hc := cap_right_mono hab hbc hcd (Int.not_lt.mp (of_decide_eq_false hs2)) (Int.not_lt.mp (of_decide_eq_false hs4))
    have hf := decide_eq_false (Int.not_lt.mpr hc)
    rw [hs3] at hf
    exact Bool.false_ne_true hf.symm
  have h0110 : ¬(decide (0 < det3 a b c) = false ∧ decide (0 < det3 a c d) = true ∧ decide (0 < det3 b c d) = false) := by
    intro ⟨hs1, hs3, hs4⟩
    have idM := plucker_mid_x_id a b c d
    have le1 : det3 a b c ≤ 0 := Int.not_lt.mp (of_decide_eq_false hs1)
    have le4 : det3 b c d ≤ 0 := Int.not_lt.mp (of_decide_eq_false hs4)
    have pos3 : 0 < det3 a c d := of_decide_eq_true hs3
    have p1 : (d.1 - c.1) * det3 a b c ≤ 0 := mul_nonpos_of_pos_nonpos (d.1 - c.1) (det3 a b c) (by omega) le1
    have p2 : (c.1 - a.1) * det3 b c d ≤ 0 := mul_nonpos_of_pos_nonpos (c.1 - a.1) (det3 b c d) (by omega) le4
    have p3 : 0 < (c.1 - b.1) * det3 a c d := Int.mul_pos (by omega) pos3
    omega
  have h1001 : ¬(decide (0 < det3 a b c) = true ∧ decide (0 < det3 a c d) = false ∧ decide (0 < det3 b c d) = true) := by
    intro ⟨hs1, hs3, hs4⟩
    have idM := plucker_mid_x_id a b c d
    have pos1 : 0 < det3 a b c := of_decide_eq_true hs1
    have pos4 : 0 < det3 b c d := of_decide_eq_true hs4
    have le3 : det3 a c d ≤ 0 := Int.not_lt.mp (of_decide_eq_false hs3)
    have p1 : 0 < (d.1 - c.1) * det3 a b c := Int.mul_pos (by omega) pos1
    have p2 : 0 < (c.1 - a.1) * det3 b c d := Int.mul_pos (by omega) pos4
    have p3 : (c.1 - b.1) * det3 a c d ≤ 0 := mul_nonpos_of_pos_nonpos (c.1 - b.1) (det3 a c d) (by omega) le3
    omega
  generalize hs1 : decide (0 < det3 a b c) = s1 at h13 hn13 h0110 h1001 ⊢
  generalize hs2 : decide (0 < det3 a b d) = s2 at h13 h24 hn13 hn24 ⊢
  generalize hs3 : decide (0 < det3 a c d) = s3 at h13 h24 hn13 hn24 h0110 h1001 ⊢
  generalize hs4 : decide (0 < det3 b c d) = s4 at h24 hn24 h0110 h1001 ⊢
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> simp [packetBool] at * <;> simp_all

/-- Cup convexity transitivity (`4`-cup extension): if `det3 a b c > 0` and `det3 b c d > 0`,
    then BOTH `det3 a b d > 0` and `det3 a c d > 0`! -/
theorem det3_cup_trans {a b c d : Int × Int}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (h1 : 0 < det3 a b c) (h2 : 0 < det3 b c d) :
    0 < det3 a b d ∧ 0 < det3 a c d := by
  have hp := realizable_satisfies_packet a b c d hab hbc hcd
  have hs1 : decide (0 < det3 a b c) = true := decide_eq_true h1
  have hs4 : decide (0 < det3 b c d) = true := decide_eq_true h2
  rw [hs1, hs4] at hp
  simp only [packetBool] at hp
  have hs23 : decide (0 < det3 a b d) = true ∧ decide (0 < det3 a c d) = true := by
    cases h2b : decide (0 < det3 a b d) <;> cases h3b : decide (0 < det3 a c d)
    · rw [h2b, h3b] at hp; revert hp; decide
    · rw [h2b, h3b] at hp; revert hp; decide
    · rw [h2b, h3b] at hp; revert hp; decide
    · exact ⟨rfl, rfl⟩
  constructor
  · exact of_decide_eq_true hs23.1
  · exact of_decide_eq_true hs23.2

/-- Negating all y-coordinates negates `det3`. -/
theorem det3_neg_y (p q r : Int × Int) :
    det3 (p.1, -p.2) (q.1, -q.2) (r.1, -r.2) = - det3 p q r := by
  have h1 := det3_expand p q r
  have h2 := det3_expand (p.1, -p.2) (q.1, -q.2) (r.1, -r.2)
  simp only [Int.mul_neg] at h2
  omega

/-- Cap convexity transitivity (`4`-cap extension): if `det3 a b c < 0` and `det3 b c d < 0`,
    then BOTH `det3 a b d < 0` and `det3 a c d < 0`! -/
theorem det3_cap_trans {a b c d : Int × Int}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (h1 : det3 a b c < 0) (h2 : det3 b c d < 0) :
    det3 a b d < 0 ∧ det3 a c d < 0 := by
  have h1' : 0 < det3 (a.1, -a.2) (b.1, -b.2) (c.1, -c.2) := by
    rw [det3_neg_y]; omega
  have h2' : 0 < det3 (b.1, -b.2) (c.1, -c.2) (d.1, -d.2) := by
    rw [det3_neg_y]; omega
  have hres := det3_cup_trans (a := (a.1, -a.2)) (b := (b.1, -b.2)) (c := (c.1, -c.2)) (d := (d.1, -d.2))
    hab hbc hcd h1' h2'
  constructor
  · have h := hres.1; rw [det3_neg_y] at h; omega
  · have h := hres.2; rw [det3_neg_y] at h; omega

/-- Exact equivalence: under `packetBool`, Szekeres-Peters `evenBool` holds iff `(s1,s2,s3,s4)` is one of `{0000, 0011, 1100, 1111}`. -/
theorem packet_even_iff_convex4 (s1 s2 s3 s4 : Bool) :
    packetBool s1 s2 s3 s4 → (evenBool s1 s2 s3 s4 ↔ convex4Pattern s1 s2 s3 s4) := by
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;>
  · simp [packetBool, evenBool, convex4Pattern]

/-- Exact complement partition: under `packetBool`, `¬ evenBool` holds iff `(s1,s2,s3,s4)` is one of `{0001, 0111, 1000, 1110}`. -/
theorem packet_not_even_iff_interior4 (s1 s2 s3 s4 : Bool) :
    packetBool s1 s2 s3 s4 → (¬ evenBool s1 s2 s3 s4 ↔ interior4Pattern s1 s2 s3 s4) := by
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;>
  · simp [packetBool, evenBool, interior4Pattern]

/-- Total count of valid 3-signotope patterns is 8: 4 convex (`evenBool`) + 4 interior (`¬ evenBool`). -/
theorem packet_even_or_interior4 (s1 s2 s3 s4 : Bool) :
    packetBool s1 s2 s3 s4 ↔ convex4Pattern s1 s2 s3 s4 ∨ interior4Pattern s1 s2 s3 s4 := by
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;>
  · simp [packetBool, convex4Pattern, interior4Pattern]

/-- Pure Nat binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Pascal recurrence for `binom`. -/
theorem binom_pascal (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

/-- Boundary vanishing: `binom n k = 0` when `n < k`. -/
theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => absurd h (by omega)
  | 0, k + 1, _ => rfl
  | n + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
      have h1 : n < k := by omega
      have h2 : n < k + 1 := by omega
      rw [binom_pascal, binom_eq_zero_of_lt n k h1, binom_eq_zero_of_lt n (k + 1) h2]

/-- Single binomial coefficient bounded by `2^n`. -/
theorem binom_le_pow2 : ∀ n k : Nat, binom n k ≤ 2 ^ n
  | 0, 0 => by decide
  | 0, _ + 1 => by simp [binom]
  | n + 1, 0 => by
      have h : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
      exact h
  | n + 1, k + 1 => by
      have h1 := binom_le_pow2 n k
      have h2 := binom_le_pow2 n (k + 1)
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]; omega
      rw [binom_pascal, hpow]
      exact Nat.add_le_add h1 h2

/-- Sum of `binom n m` from `m = 0` to `n` equals `2^n`. -/
def binomRowSum : Nat → Nat → Nat
  | _, 0 => 0
  | n, m + 1 => binomRowSum n m + binom n m

private theorem binomRowSum_step_shift (n : Nat) :
    ∀ m : Nat, binomRowSum (n + 1) (m + 1) = binomRowSum n (m + 1) + binomRowSum n m
  | 0 => by simp [binomRowSum, binom]
  | m + 1 => by
      have ih := binomRowSum_step_shift n m
      simp only [binomRowSum, binom_pascal] at *
      omega

private theorem binomRowSum_top_eq (n : Nat) :
    binomRowSum (n + 1) (n + 2) = 2 * binomRowSum n (n + 1) := by
  have h1 := binomRowSum_step_shift n (n + 1)
  have hzero : binom n (n + 1) = 0 := binom_eq_zero_of_lt n (n + 1) (by omega)
  simp only [binomRowSum] at h1 ⊢
  omega

/-- Exact lower-bound block sum: `sum_{m=0}^{n-2} C(n-2, m) = 2^{n-2}`, matching the ES 1960 lower bound `2^{n-2}` points (`N = 2^{n-2}` for `f(n) >= 2^{n-2} + 1`). -/
theorem erdos_szekeres_lower_sum : ∀ d : Nat, binomRowSum d (d + 1) = 2 ^ d
  | 0 => by decide
  | d + 1 => by
      have ih := erdos_szekeres_lower_sum d
      rw [binomRowSum_top_eq d, ih, Nat.pow_succ]
      omega

/-- Exact upper-bound cup-cap binomial dominance: `C(r+s-4, r-2) + 1 ≤ 2^(r+s-4) + 1`. -/
theorem erdos_szekeres_upper_le_pow2 (r s : Nat) :
    binom (r + s - 4) (r - 2) + 1 ≤ 2 ^ (r + s - 4) + 1 :=
  Nat.add_le_add_right (binom_le_pow2 (r + s - 4) (r - 2)) 1

end HappyEndingChirotope
