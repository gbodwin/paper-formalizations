/-! Finite checks of the printed arguments on pp. 13 and 29.
Words use natural numbers a,b,c,d,e,f,g,z = 0,1,2,3,4,5,6,7.
All indices start at zero. These checks use kernel reduction. -/
namespace UniqueShortestPaths.PrintedTests

/-- The only arcs are ux, xv and vu. The simple paths have zero, one
or two edges. The proposed shortcut uv has cost 10+20-2. -/
def prices : List Int := [0,10,20,-29,10+20,20-29,-29+10]

theorem gap_test :
    0 < (10 + 20 - 29 : Int) ∧
    prices.all (fun a => prices.all (fun b => decide (a < b → 2 < b - a))) = true ∧
    (10 + 20 - 2 - 29 : Int) < 0 := by decide +kernel

abbrev Word := List Nat
abbrev Family := List Word
abbrev Slot := Nat × Nat

def P : Family := [[0,2,3],[1,7,3,0],[2,0,7,1],[3,1,2],
  [0,7,5],[0,4,6],[1,7,6],[1,4,5]]
def Q : Family := [[0,7,1,7,3],[1,2,0],[2,3,1],[3,0,2],
  [0,4,5],[0,7,6],[1,4,6],[1,7,5]]
def R : Family := [0,7,3] :: [7,1,7] :: Q.tail

def ends (p : Word) := (p.headD 0,p.getLastD 0)
def steps (p : Word) := p.zip p.tail
def proper (C : Family) : Bool :=
  let arcs := C.flatMap steps
  C.all fun p => decide (3 ≤ p.length) &&
    (decide p.Nodup || (decide p.tail.Nodup && (ends p).1 == (ends p).2)) &&
    !(arcs.contains (ends p))

def pieces (p : Word) : Family :=
  (List.range p.length).flatMap fun i =>
    (List.range (p.length - i - 1)).map fun j => (p.drop i).take (j+2)

def consistent (C : Family) : Bool :=
  let parts := C.flatMap pieces
  parts.all fun p => parts.all fun q => ends p != ends q || p == q

def matching : List (Slot × Slot) := [
  ((0,0),(3,1)), ((0,1),(2,0)), ((1,0),(7,0)), ((6,0),(0,2)),
  ((1,1),(0,3)), ((1,2),(3,0)), ((2,0),(1,1)), ((2,1),(5,0)),
  ((4,0),(0,0)), ((2,2),(0,1)), ((3,0),(2,1)), ((3,1),(1,0)),
  ((4,1),(7,1)), ((5,0),(4,0)), ((5,1),(6,1)), ((6,1),(5,1)),
  ((7,0),(6,0)), ((7,1),(4,1))]

def side (C : Family) (s : Slot) := (steps (C[s.1]?.getD []))[s.2]?
def slots (C : Family) := (List.range C.length).flatMap fun i =>
  (List.range (C[i]?.getD []).tail.length).map fun j => (i,j)

def exactSlots (A B : List Slot) :=
  decide A.Nodup && decide B.Nodup && A.all (B.contains ·) && B.all (A.contains ·)

theorem input :
    proper P = true ∧ proper R = true ∧
    P.all (fun p => decide p.Nodup) = true ∧ consistent P = true ∧
    P.any (fun p => R.contains p) = false ∧
    Q[0]? = some [0,7,1,7,3] ∧ P.map ends = Q.map ends := by
  set_option maxRecDepth 8000 in
    decide +kernel

theorem valid_matches :
    exactSlots (matching.map Prod.fst) (slots P) = true ∧
    exactSlots (matching.map Prod.snd) (slots Q) = true ∧
    matching.all (fun r => side P r.1 == side Q r.2) = true := by
  set_option maxRecDepth 8000 in
    decide +kernel

/-- No vertex labelling respecting these same ordinary matches can
separate the two z positions, even if further identifications are allowed. -/
theorem forced {W : Type _} (p q : Nat → Nat → W)
    (h : ∀ i j k l, ((i,j),(k,l)) ∈ matching →
      p i j = q k l ∧ p i (j+1) = q k (l+1)) :
    q 0 1 = q 0 3 :=
  (h 4 0 0 0 (by decide)).2.symm.trans
    ((h 4 1 7 1 (by decide)).1.trans
      ((h 1 0 7 0 (by decide)).2.symm.trans (h 1 1 0 3 (by decide)).1))

end UniqueShortestPaths.PrintedTests
