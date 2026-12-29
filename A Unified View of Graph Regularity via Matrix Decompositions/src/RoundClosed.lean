import RoundReturn
namespace GraphRegularity.Gate.Run
inductive State where
  | prepare (p : Pool.State)
  | choose (g : Tape) (t : Rows) (s : Scan)
  | read (g : Tape) (y : Bool) (r : Return.State)
  | done (g : Tape) (y : Bool) (v : Tape)
deriving Repr

def step (m b : Bool) : State → Option State
  | .prepare p =>
    match Pool.step m b p with
    | some q => some (.prepare q)
    | none => match p with
      | .ready t g d f z => some (.choose g t (.load d f [] 0 0 z))
      | _ => none
  | .choose g t s =>
    match tick s with
    | some s' => some (.choose g t s')
    | none => match s with
      | .out d j y => some (.read g y (.drop d t j))
      | _ => none
  | .read g y r =>
    match Return.step r with
    | some u => some (.read g y u)
    | none => match r with
      | .done v => some (.done g y v)
      | _ => none
  | .done .. => none

def returnTime (n k : ℕ) := (k+1)*(width n+1)+1+((k+1)*(n+1)+n+3)+1
def duration (n k : ℕ) :=
  Pool.totalTime n k + (budget (width n) k + (returnTime n k+1)+1)
def beginRun (n : ℕ) (a : Rows) (g : Tape) := State.prepare (Pool.beginPool n a g)
theorem durationMono (n : ℕ) {k q : ℕ} (h : k ≤ q) : duration n k ≤ duration n q := by
  unfold duration Pool.totalTime returnTime
  rw [polynomial,polynomial]
  gcongr

variable {V : Type} [DecidableEq V] (l : List V)
theorem finish (m b : Bool) (g : Tape) (d : Store) (L : List (Finset V)) (j : ℕ)
    (hj : j < L.length) (y : Bool) :
    Within (step m b) (d.length+1+(L.length*(l.length+1)+l.length+3)+1)
      (.read g y (.drop d (Pool.saved l L) j)) (.done g y (mask l L[j])) := by
  have r := ((Return.dropT d (Pool.saved l L) j).trans (Return.pick l L j hj)).lift
    (g := step m b) (.read g y) (by intro x z h; simp only [step,h])
  exact (Within.exactT r).trans (.one rfl)

variable [Fintype V] (hn : l.Nodup) (hu : l.toFinset = Finset.univ)
variable (g : V → V → Bool) (m b : Bool)
include hn hu

theorem close (L : List (Finset V)) :
    let n := l.length
    let graph := Edges.matrix g l l
    let ok := halves m n
    let S := (TableRun.scan (graphQ g) ok b L).1
    Within (step m b) (duration n L.length)
      (beginRun n (Pool.input l L) graph) (.done graph (ok S.card) (mask l S)) := by
  intro n graph ok S
  let M := L ++ [∅]
  let scores := points (graphQ g) b
  let d := table (width n) (M.map scores)
  have a := (Pool.ready l hn hu g m b L).lift (g := step m b) State.prepare
    (by intro x z h; simp only [step,h])
  obtain ⟨j,hj,e,u⟩ := scanTime scores (accepts ok) ∅ (width n) L (fitsPoints l hn hu g b)
  have eq : M[j] = S := e.trans (agrees _ _ _ _)
  have r := (Within.fromRun u).lift (g := step m b) (.choose graph (Pool.saved l M))
    (by intro x z h; simp only [step,h])
  have v := finish l m b graph d M j hj (ok S.card)
  have ed : d.length = (L.length+1)*(width n+1) := by simp [d,M]
  have el : M.length = L.length+1 := by simp [M]
  rw [ed,eq,el] at v
  rw [show winner scores (accepts ok) ∅ L = S from agrees _ _ _ _] at r
  exact a.trans (.cons rfl (r.trans (.cons rfl v)))

theorem complete (L : List (Finset V)) :
    let n := l.length
    let graph := Edges.matrix g l l
    let ok := halves m n
    let S := (TableRun.scan (graphQ g) ok b L).1
    (Trace.advance (step m b))^[duration n L.length]
      (beginRun n (Pool.input l L) graph) = .done graph (ok S.card) (mask l S) :=
  (close l hn hu g m b L).run rfl

end GraphRegularity.Gate.Run
