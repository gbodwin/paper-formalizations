import UniqueShortestPaths.Examples
import UniqueShortestPaths.FigureEight

/-! Direct finite incidence checks for Figures 3–6, 8 and 9.
A closing side is keyed by its matching index. Ordinary sides are
keyed by directed endpoints (unordered in Figure 8), checked to be unique per color
in these examples. The gray words are already read backwards. -/
namespace UniqueShortestPaths.DiagramChecks
open Examples
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

abbrev Family := List (List Nat)
abbrev Side := Nat × Nat × Nat × Bool

def read {m n : Nat} (p : Fin m → Path (Fin n)) : Family :=
  List.ofFn fun i => (p i).nodes.map Fin.val

def sides (P : Family) : List Side :=
  P.zipIdx.flatMap fun (p,i) =>
    (p.zip p.tail).map (fun (a,b) => (i,a,b,false)) ++
      [(i,p.getLastD 0,p.headD 0,true)]

def key (ordered : Bool) (s : Side) :=
  let (i,a,b,mark) := s
  (if mark then some i else none,if ordered then a else min a b,if ordered then b else max a b)

def paired (ordered : Bool) (P Q : Family) : Bool :=
  let a := (sides P).map (key ordered)
  let b := (sides Q).map (key ordered)
  decide a.Nodup && decide b.Nodup && a.length == b.length &&
    a.all (b.contains ·) && P.length == Q.length &&
    (P.zip Q).all fun (p,q) => p.head? == q.head? && p.getLast? == q.getLast?

/-- A seam stores the incident face numbers, the two endpoints, and
whether going across it changes the sign required by the readings. -/
abbrev Seam := Nat × Nat × Nat × Nat × Bool
def seams (ordered : Bool) (P Q : Family) : List Seam :=
  (sides P).filterMap fun s =>
    ((sides Q).find? fun t => key ordered s == key ordered t).map fun t =>
      (s.1,P.length+t.1,s.2.1,s.2.2.1,s.2.1 != t.2.1)

def flood (edges : List (Nat × Nat)) (start : Nat) : List Nat :=
  (List.range 6).foldl (fun seen _ => edges.foldl (fun acc (i,j) =>
    if acc.contains i then acc.insert j else if acc.contains j then acc.insert i else acc) seen) [start]

def connected (edges : List (Nat × Nat)) (vertices : List Nat) : Bool :=
  let reached := flood edges (vertices.headD 0)
  vertices.all (reached.contains ·)

/-- Each face appears at most once at each vertex. Its two neighboring
sides in the face give degree two in the vertex link. -/
def link (faces : Family) (S : List Seam) (x : Nat) : Bool :=
  let incident := (faces.zipIdx.filter fun (w,_) => w.contains x).map Prod.snd
  let edges := (S.filter fun (_,_,a,b,_) => a == x || b == x).map fun (i,j,_,_,_) => (i,j)
  connected edges incident && incident.all fun i =>
    (edges.filter fun (j,k) => i == j || i == k).length == 2

def check (P Q : Family) (v e chi : Nat) (orientable : Bool) : Bool :=
  let S := seams orientable P Q
  let faces := P ++ Q
  let verts := faces.flatten.eraseDups
  let dual := S.map fun (i,j,_,_,_) => (i,j)
  let lifted := S.flatMap fun (i,j,_,_,flip) =>
    [(2*i,2*j + flip.toNat),(2*i+1,2*j + (!flip).toNat)]
  faces.all (fun w => decide w.Nodup && decide (3 ≤ w.length)) &&
  P.all (fun p => !(Q.contains p) && !(Q.contains p.reverse)) &&
  paired orientable P Q && verts.length == v && S.length == e && v + faces.length == e + chi &&
  connected dual (List.range faces.length) && verts.all (link faces S) &&
  (if orientable then S.all (fun s => !s.2.2.2.2)
   else (flood lifted 0).contains 1)

def fig (b : Bool) : Family :=
  [(false,false),(false,true),(true,false),(true,true)].map fun j =>
    (figure b j).nodes.map Fin.val

theorem sphere3 : check (fig false) (fig true) 6 12 2 true = true := by decide +kernel
theorem sphere4 : check (read four) (read fourRival) 8 18 2 true = true := by decide +kernel
theorem sphere5 : check (read five) (read fiveRival) 10 20 2 true = true := by decide +kernel
theorem torus6 : check (read six) (read sixRival) 4 12 0 true = true := by decide +kernel
theorem klein8 :
    check (read FigureEight.colorful) (read FigureEight.gray) 12 24 0 false = true := by
  decide +kernel
theorem sphere9 : check (read nine) (read nineRival) 6 12 2 true = true := by decide +kernel

end UniqueShortestPaths.DiagramChecks
