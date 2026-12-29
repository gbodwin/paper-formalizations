import HandoffReplay
namespace DynamicSpanners.Regroup.Link
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

structure Cursor (V : Type*) where
  todo : Finset V
  makeTask : V → Task V

def Cursor.list (c : Cursor V) := c.todo.sort.map c.makeTask
def stopped (V : Type*) : Cursor V := ⟨∅,fun x => .inl (.visit (x,x))⟩
def Cursor.skip (c : Cursor V) (h : c.todo.Nonempty) : Cursor V :=
  {c with todo := c.todo.erase (c.todo.min' h)}

omit [Fintype V] in
theorem skip_ok (c : Cursor V) (h : c.todo.Nonempty) :
    c.list = c.makeTask (c.todo.min' h) :: (c.skip h).list := by
  have e : c.todo.sort = c.todo.min' h :: (c.todo.erase (c.todo.min' h)).sort := by
    have a := sort_insert (· ≤ ·) (s := c.todo.erase (c.todo.min' h))
      (a := c.todo.min' h) (fun b t => min'_le _ b (mem_erase.mp t).2) (notMem_erase _ _)
    rwa [insert_erase (min'_mem _ h)] at a
  rw [Cursor.list,e]; rfl

def initScan (S : Finset V) (g : Scene V) (f : Job V → Task V) : Op V → Cursor V
  | .cell u (j,x) =>
    if x ∈ S then ⟨insert x (g.cells u j),fun v => f (.visit (u,v))⟩ else stopped V
  | _ => stopped V

def head : Instr V → Task V
  | .inl z => .inl (.beginOp z)
  | .inr z => .inr (.beginOp z)

def cursor (S : Finset V) (g : Stack V) : Instr V → Cursor V
  | .inl z => initScan S g.1 Sum.inl z
  | .inr z => initScan S g.2 Sum.inr z

omit [Fintype V] in
theorem issue_ok (S : Finset V) (g : Stack V) (z : Instr V) :
    issue S g z = head z :: (cursor S g z).list := by
  have aux (s : Scene V) (f : Job V → Task V) (a : Op V) :
      (jobs S s a).map f = f (.beginOp a) :: (initScan S s f a).list := by
    cases a with
    | cell u p =>
      obtain ⟨j,x⟩ := p
      by_cases h : x ∈ S <;>
        simp [jobs,scan,initScan,h,Cursor.list,stopped,Function.comp_def]
    | arc | idle => simp [jobs,scan,initScan,Cursor.list,stopped]
  cases z <;> exact aux _ _ _

def raw (w : Server V) : Stack V := (w.1.state,w.2.state)
theorem begin_ok (S : Finset V) (w : Server V) (z : Instr V) :
    raw (execute S w (head z)) = drive (raw w) z := by cases z <;> rfl

/-- A paused worker holds a private scan root and a FIFO of unexpanded
instructions. No unfinished worker reads a newer master's row. -/
structure Engine (V : Type*) where
  core : Server V
  scan : Cursor V
  fifo : List (Instr V)

def post (w : Engine V) (z : Instr V) := {w with fifo := w.fifo ++ [z]}

def pulse (S : Finset V) (w : Engine V) : Engine V :=
  if h : w.scan.todo.Nonempty then
    {w with core := execute S w.core (w.scan.makeTask (w.scan.todo.min' h)),scan := w.scan.skip h}
  else match w.fifo with
    | [] => w
    | z::zs => ⟨execute S w.core (head z),cursor S (raw w.core) z,zs⟩

/-- Logical expansion for the simulation argument only. -/
def expand (S : Finset V) (g : Stack V) : List (Instr V) → List (Task V)
  | [] => []
  | z::zs => issue S g z ++ expand S (drive g z) zs

def waitList (S : Finset V) (w : Engine V) :=
  w.scan.list ++ expand S (raw w.core) w.fifo

def target (w : Engine V) := w.fifo.foldl drive (raw w.core)

omit [Fintype V] in
theorem post_ok (S : Finset V) (w : Engine V) (z : Instr V) :
    waitList S (post w z) = waitList S w ++ issue S (target w) z ∧
    target (post w z) = drive (target w) z := by
  have ex (g : Stack V) (l : List (Instr V)) :
      expand S g (l++[z]) = expand S g l ++ issue S (l.foldl drive g) z := by
    induction l generalizing g with
    | nil => simp [expand]
    | cons a as ih => simp [expand,ih,List.append_assoc]
  simp [post,waitList,ex,target,List.foldl_append,List.append_assoc]

/-- The current cursor contains visits only. -/
def Clean (c : Cursor V) : Prop :=
  ∀ v, ∃ e : Edge V, c.makeTask v = .inl (.visit e) ∨ c.makeTask v = .inr (.visit e)

omit [Fintype V] in
theorem cursor_clean (S : Finset V) (g : Stack V) (z : Instr V) :
    Clean (cursor S g z) := by
  intro v
  cases z with
  | inl op | inr op =>
    cases op with
    | cell u p =>
      obtain ⟨j,x⟩ := p
      by_cases h : x ∈ S <;> simp [cursor,initScan,h,stopped]
    | arc | idle => simp [cursor,initScan,stopped]

theorem pulse_ok (S : Finset V) (w : Engine V) (h : Clean w.scan) :
    let q := pulse S w
    Clean q.scan ∧ target q = target w ∧ waitList S q = (waitList S w).drop 1 ∧
      q.core = ((waitList S w).take 1).foldl (execute S) w.core := by
  dsimp only [pulse]
  split
  next p =>
    obtain ⟨e,b⟩ := h (w.scan.todo.min' p)
    have eq : raw (execute S w.core (w.scan.makeTask (w.scan.todo.min' p))) = raw w.core := by
      rcases b with b|b <;> rw [b] <;> rfl
    refine ⟨h,?_,?_,?_⟩ <;> simp [target,waitList,skip_ok w.scan p,eq]
  next n =>
    have none : w.scan.list = [] := by
      simp [Cursor.list,not_nonempty_iff_eq_empty.mp n]
    cases e : w.fifo with
    | nil => simp [waitList,e,none,expand,h]
    | cons z zs =>
      refine ⟨cursor_clean _ _ _,?_,?_,?_⟩ <;>
        simp [target,waitList,e,none,expand,begin_ok,issue_ok]

end DynamicSpanners.Regroup.Link
