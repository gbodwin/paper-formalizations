import OnlineReachabilityPreservers.AssignmentNativeForward

/-! A stack controller for Algorithm 3. The rules operate on untyped streams.
All graph computations run on the native forward machine. The remaining operations
are scans, copies, delimiter tests and unary counter updates. Times are upper bounds. -/
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section


def key (i : ℕ) := units i ++ [token none]
def pair (d : Arc n) := key d.1.val ++ key d.2.val
def readField : Word → Word × Word
  | [] => ([],[])
  | c::cs => if c = token none then ([c],cs) else
    let t := readField cs
    (c::t.1,t.2)
def splitRow (s : Word) :=
  let t := readField s
  let u := readField t.2
  (t.1 ++ u.1,u.2)

def loadTrial (g h p f e : Word) : AssignmentTrial.Frame where
  work i := if i = 8 then h else if i = 11 then (readField e).1 else
    if i = 29 then (readField e).2 else if i = 36 then g else []
  quota := p
  budget := f

/-- Two directed transfers allow a non-destructive copy. Give each live word
eight passes, including the empty-stack tests and a branch. -/
def sweep (s : Word) := 8*(s.length+1)
def bill (g h p f e : Word) (t : ℕ) :=
  let input := sweep g + sweep h + sweep p + sweep f + sweep e
  let growth := steinerFinTM2PushBound (AssignmentTrial.machine AssignmentTrial.worker)*t
  input + t + 102*(input + 8*(growth+1))

/-- Pay for a fresh forward frame, its native transitions, output copies and
sweeping all 94+8 worker tapes. The flag, adjacency and path are read off the
halted frame, including the failure / successful empty path distinction. -/
structure Call (g h p f e : Word) (b : Bool) (j path : Word) (time : ℕ) where
  last : AssignmentTrial.Frame
  ticks : ℕ
  run : AssignmentTrial.Run AssignmentTrial.worker (.scan false) (loadTrial g h p f e)
    none last ticks
  accepted : last.answer = [flag b]
  purchase : last.work 8 = j
  selected : last.work 35 = path
  paid : bill g h p f e ticks ≤ time

structure Hit where
  edge : Word
  rest : Word
  newRows : Word
  path : Word

def putBack (e : Word) (a : Hit) := {a with rest := e ++ a.rest}

/-- On a miss keep the two fields on a return stack. On success unwind the
skipped rows in front of the unscanned suffix. The hit itself is removed. -/
inductive Scan (g h p f : Word) : Word → Option Hit → ℕ → Type where
  | empty {t} (pay : 1 ≤ t) : Scan g h p f [] none t
  | take {q e r j a u t} (live : q ≠ []) (head : splitRow q = (e,r))
      (test : Call g h p f e true j a u) (pay : sweep q + u ≤ t) :
      Scan g h p f q (some ⟨e,r,j,a⟩) t
  | skip {q e r j a answer u v t} (live : q ≠ []) (head : splitRow q = (e,r))
      (test : Call g h p f e false j a u) (tail : Scan g h p f r answer v)
      (pay : sweep q + u + v ≤ t) :
      Scan g h p f q (answer.map (putBack e)) t

/-- Always compute the frozen reply once. A successful earlier assignment
overrides that reply during unwinding. No artificial purchase at the leaf. -/
inductive Phase (g p f d : Word) : Word → Word → Word → Word → Word → Word → ℕ → Type where
  | freeze {k h q b j a u v t}
      (done : k = [] ∧ v = 0 ∨ Nonempty (Scan g h p f q none v))
      (test : Call g h p f d b j a u) (pay : 1 + v + u ≤ t) :
      Phase g p f d k h q k h a t
  | buy {k h q c hit z l a u v t}
      (scan : Scan g h p f q (some hit) u)
      (tail : Phase g p f d k hit.newRows hit.rest z l a v)
      (pay : 1 + u + sweep d + sweep hit.edge + v ≤ t) :
      Phase g p f d (c::k) h q z l (if hit.edge = d then hit.path else a) t

/-- The residual quota is nonempty iff fewer than p demands were bought.
The graph is counted by two field terminators per edge. -/
def certified (r h f : Word) := r ≠ [] ∧ fields h ≤ f.length
instance (r h f : Word) : Decidable (certified r h f) := by unfold certified; infer_instance
def checkCost (p h f : Word) := sweep p + sweep h + sweep f

inductive Search (g p d q : Word) : Word → Word → Word → Word → ℕ → Type where
  | stop {left f r h a u t}
      (run : Phase g p f d p [] q r h a u)
      (done : certified r h f ∨ left = [])
      (pay : u + checkCost p h f ≤ t) :
      Search g p d q left f f a t
  | again {left f r h a u v t b path x y}
      (run : Phase g p f d p [] q r h a u)
      (miss : ¬certified r h f)
      (tail : Search g p d q left (flag true::flag true::f) b path v)
      (pay : u + checkCost p h f + v ≤ t) :
      Search g p d q (x::y::left) f b path t

end
end OnlineReachabilityPreservers.AssignmentController
