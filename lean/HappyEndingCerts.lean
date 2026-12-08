import HappyEndingChirotope

/-!
# Concrete Zero-Axiom Kernel `decide` Certificates for Erdos #107 (`C_Lean_01`–`C_Lean_16`)

Zero `Classical.choice`, zero `sorryAx`, compiled with `-DwarningAsError=true`.
Uses structurally recursive `buildT` / `buildES` constructions, direct structural
`List` pruning for convex `k`-gons / cups / caps, and pure boolean branching over
all `2^10 = 1024` abstract 3-signotope assignments on 5 points (`ES(4) <= 5`).
-/

namespace HappyEndingCerts

open HappyEndingChirotope

/-- Structurally recursive cup/cap-free integer block helper using explicit fuel. -/
def buildTAux : Nat → Nat → Nat → Int → Int → Int → Int → List (Int × Int)
  | 0, _, _, x0, y0, _, _ => [(x0, y0)]
  | fuel + 1, k, l, x0, y0, dx, dy =>
      if k ≤ 2 || l ≤ 2 then [(x0, y0)]
      else
        let dySub := if dy ≥ 16 then dy / 16 else 1
        let p1 := buildTAux fuel (k - 1) l x0 y0 (dx / 4) dySub
        let p2 := buildTAux fuel k (l - 1) (x0 + dx / 2) (y0 + dy / 2) (dx / 4) dySub
        p1 ++ p2

/-- Recursive cup/cap-free integer block constructor `T(k, l)` of size `C(k+l-4, k-2)`. -/
def buildT (k l : Nat) (x0 y0 dx dy : Int) : List (Int × Int) :=
  buildTAux (k + l) k l x0 y0 dx dy

/-- Build block `m` (from `0` to `n - 2`) shifted onto the convex parabola `(m*scale, m^2*scale)`. -/
def buildESBlocks (n : Nat) (dx dy scale : Int) : Nat → List (Int × Int)
  | 0 => []
  | count + 1 =>
      let prev := buildESBlocks n dx dy scale count
      let m := Int.ofNat count
      let cx := m * scale
      let cy := m * m * scale
      let raw := buildT (count + 2) (n - count) 0 0 dx dy
      prev ++ raw.map (fun p => (cx + p.1, cy + p.2))

/-- Full `2^{n-2}` lower-bound construction `buildES n` for `ES(n) >= 2^{n-2} + 1`. -/
def buildES (n : Nat) (dx dy scale : Int) : List (Int × Int) :=
  buildESBlocks n dx dy scale (n - 1)

def xIncreasingFrom (prev : Int) : List (Int × Int) → Bool
  | [] => true
  | b :: rest => decide (prev < b.1) && xIncreasingFrom b.1 rest

/-- Strictly increasing x-coordinates on a sorted point list. -/
def xIncreasing : List (Int × Int) → Bool
  | [] => true
  | a :: rest => xIncreasingFrom a.1 rest

def pairWithAll (a b : Int × Int) : List (Int × Int) → Bool
  | [] => true
  | c :: rest => (decide (det3 a b c < 0) || decide (0 < det3 a b c)) && pairWithAll a b rest

def pointWithPairs (a : Int × Int) : List (Int × Int) → Bool
  | [] => true
  | b :: rest => pairWithAll a b rest && pointWithPairs a rest

def allTriplesNonZero : List (Int × Int) → Bool
  | [] => true
  | a :: rest => pointWithPairs a rest && allTriplesNonZero rest

/-- Check pairwise strictly increasing x-coordinates and nonzero `det3` on all triples. -/
def checkGeneralPosition (pts : List (Int × Int)) : Bool :=
  xIncreasing pts && allTriplesNonZero pts

/-- Exact `even` parity test on `a < b < c < d` in `Z^2`. -/
def quadEvenPts (a b c d : Int × Int) : Bool :=
  let s1 := decide (0 < det3 a b c)
  let s2 := decide (0 < det3 a b d)
  let s3 := decide (0 < det3 a c d)
  let s4 := decide (0 < det3 b c d)
  !(((s1.xor s2).xor s3).xor s4)

def checkTriple3 (d a b : Int × Int) : List (Int × Int) → Bool
  | [] => true
  | c :: cs => quadEvenPts c b a d && checkTriple3 d a b cs

def checkTriple2 (d a : Int × Int) : List (Int × Int) → Bool
  | [] => true
  | b :: bs => checkTriple3 d a b bs && checkTriple2 d a bs

/-- Given `chosenRev = [p_{m-1}, ..., p_0]` in reverse x-order and new point `d`, check all 4-subsets `(c,b,a,d)`. -/
def checkTriple1 (d : Int × Int) : List (Int × Int) → Bool
  | [] => true
  | a :: as => checkTriple2 d a as && checkTriple1 d as

/-- Structurally recursive pruned search for a convex `k`-subset (every 4-subset satisfies `even`). -/
def hasConvexKGo (need : Nat) (chosenRev : List (Int × Int)) : List (Int × Int) → Bool
  | [] => decide (need == 0)
  | p :: rest =>
      match need with
      | 0 => true
      | n + 1 =>
          if rest.length < n then false
          else
            (checkTriple1 p chosenRev && hasConvexKGo n (p :: chosenRev) rest) ||
            hasConvexKGo (n + 1) chosenRev rest

/-- Check whether x-sorted `pts` contains a convex `k`-subset. -/
def hasConvexK (pts : List (Int × Int)) (k : Nat) : Bool :=
  hasConvexKGo k [] pts

def hasCupGo (need : Nat) (prev2 prev1 : Option (Int × Int)) : List (Int × Int) → Bool
  | [] => decide (need == 0)
  | p :: rest =>
      match need with
      | 0 => true
      | n + 1 =>
          if rest.length < n then false
          else
            let ok := match prev2, prev1 with
              | some a, some b => decide (0 < det3 a b p)
              | _, _ => true
            (ok && hasCupGo n prev1 (some p) rest) || hasCupGo (n + 1) prev2 prev1 rest

/-- Check whether x-sorted `pts` contains a strictly positive `k`-cup. -/
def hasCupK (pts : List (Int × Int)) (k : Nat) : Bool :=
  hasCupGo k none none pts

def hasCapGo (need : Nat) (prev2 prev1 : Option (Int × Int)) : List (Int × Int) → Bool
  | [] => decide (need == 0)
  | p :: rest =>
      match need with
      | 0 => true
      | n + 1 =>
          if rest.length < n then false
          else
            let ok := match prev2, prev1 with
              | some a, some b => decide (det3 a b p < 0)
              | _, _ => true
            (ok && hasCapGo n prev1 (some p) rest) || hasCapGo (n + 1) prev2 prev1 rest

/-- Check whether x-sorted `pts` contains a strictly negative `l`-cap. -/
def hasCapL (pts : List (Int × Int)) (l : Nat) : Bool :=
  hasCapGo l none none pts

def packetQuadB (s1 s2 s3 s4 : Bool) : Bool :=
  (s1 == s2 && s2 == s3) || (s1 == s2 && s3 == s4) || (s2 == s3 && s3 == s4)

def evenQuadB (s1 s2 s3 s4 : Bool) : Bool :=
  !(((s1.xor s2).xor s3).xor s4)

/-- Pure boolean verification of one 10-triple assignment `(t012..t234)` for `ES(4) <= 5`. -/
def check5SignotopeB (t012 t013 t014 t023 t024 t034 t123 t124 t134 t234 : Bool) : Bool :=
  let pOk :=
    packetQuadB t012 t013 t023 t123 &&
    packetQuadB t012 t014 t024 t124 &&
    packetQuadB t013 t014 t034 t134 &&
    packetQuadB t023 t024 t034 t234 &&
    packetQuadB t123 t124 t134 t234
  if !pOk then true
  else
    evenQuadB t012 t013 t023 t123 ||
    evenQuadB t012 t014 t024 t124 ||
    evenQuadB t013 t014 t034 t134 ||
    evenQuadB t023 t024 t034 t234 ||
    evenQuadB t123 t124 t134 t234

@[inline] def forallBool (f : Bool → Bool) : Bool := f false && f true

/-- Check abstract `packet` across all `2^10 = 1024` boolean sign assignments on 5 points (`ES(4) <= 5`). -/
def checkES4UniversalSAT5 : Bool :=
  forallBool fun t012 =>
  forallBool fun t013 =>
  forallBool fun t014 =>
  forallBool fun t023 =>
  forallBool fun t024 =>
  forallBool fun t034 =>
  forallBool fun t123 =>
  forallBool fun t124 =>
  forallBool fun t134 =>
  forallBool fun t234 =>
    check5SignotopeB t012 t013 t014 t023 t024 t034 t123 t124 t134 t234

def addBoolCounts (c1 c2 : Nat × Nat) : Nat × Nat :=
  (c1.1 + c2.1, c1.2 + c2.2)

/-- Count valid 3-signotope patterns out of 16 boolean 4-tuples, and how many satisfy `even`. -/
def countPacketAndEven : Nat × Nat :=
  let step4 (s1 s2 s3 s4 : Bool) : Nat × Nat :=
    (if packetQuadB s1 s2 s3 s4 then 1 else 0,
     if packetQuadB s1 s2 s3 s4 && evenQuadB s1 s2 s3 s4 then 1 else 0)
  let step3 (s1 s2 s3 : Bool) := addBoolCounts (step4 s1 s2 s3 false) (step4 s1 s2 s3 true)
  let step2 (s1 s2 : Bool) := addBoolCounts (step3 s1 s2 false) (step3 s1 s2 true)
  let step1 (s1 : Bool) := addBoolCounts (step2 s1 false) (step2 s1 true)
  addBoolCounts (step1 false) (step1 true)

-- ============================================================================
-- 16 Zero-Axiom Kernel `decide` Certificates (C_Lean_01 .. C_Lean_16)
-- ============================================================================

theorem cert01_plucker_syzygy_concrete :
    det3 (0, 0) (3, 5) (7, 2) - det3 (0, 0) (3, 5) (11, 9) +
    det3 (0, 0) (7, 2) (11, 9) - det3 (3, 5) (7, 2) (11, 9) = 0 := by decide

theorem cert02_packet_count_8_and_4_even :
    countPacketAndEven = (8, 4) := by decide

theorem cert03_shear_preserves_sample_triangle :
    det3 (1, 2 + 7 * 1) (4, 9 + 7 * 4) (10, 3 + 7 * 10) = det3 (1, 2) (4, 9) (10, 3) := by decide

theorem cert04_es4_lower_len_4 :
    (buildES 4 1024 64 10000).length = 4 := by decide

theorem cert05_es4_lower_general_position :
    checkGeneralPosition (buildES 4 1024 64 10000) = true := by decide

theorem cert06_es4_lower_no_convex4 :
    hasConvexK (buildES 4 1024 64 10000) 4 = false := by decide

theorem cert07_es5_lower_len_8 :
    (buildES 5 1024 64 10000).length = 8 := by decide

theorem cert08_es5_lower_general_position :
    checkGeneralPosition (buildES 5 1024 64 10000) = true := by decide

theorem cert09_es5_lower_no_convex5 :
    hasConvexK (buildES 5 1024 64 10000) 5 = false := by decide

theorem cert10_es6_lower_len_16 :
    (buildES 6 1024 64 10000).length = 16 := by decide

theorem cert11_es6_lower_general_position :
    checkGeneralPosition (buildES 6 1024 64 10000) = true := by decide

theorem cert12_es6_lower_no_convex6 :
    hasConvexK (buildES 6 1024 64 10000) 6 = false := by decide

theorem cert13_cup_cap_T34_witness :
    let t := buildT 3 4 0 0 1024 64
    t.length = 3 && checkGeneralPosition t && !(hasCupK t 3) && !(hasCapL t 4) = true := by decide

theorem cert14_cup_cap_T44_witness :
    let t := buildT 4 4 0 0 1024 64
    t.length = 6 && checkGeneralPosition t && !(hasCupK t 4) && !(hasCapL t 4) = true := by decide

theorem cert15_es4_upper_all_1024_signotopes_force_convex4 :
    checkES4UniversalSAT5 = true := by decide

theorem cert16_es_bounds_and_gaps_n3_to_n8 :
    (List.map (fun n => (n, 2 ^ (n - 2) + 1, binom (2 * n - 4) (n - 2) + 1)) [3, 4, 5, 6, 7, 8]) =
      [(3, 3, 3), (4, 5, 7), (5, 9, 21), (6, 17, 71), (7, 33, 253), (8, 65, 925)] := by decide

end HappyEndingCerts
