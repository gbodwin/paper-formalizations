import AddrIO
namespace GraphRegularity.Gate.Addr
open Machine
inductive Reg where
  | size | p | q | i | j | tmp | ptr
deriving DecidableEq, Repr
abbrev Bank := Reg → ℕ
abbrev put (r : Bank) (x : Reg) (v : ℕ) := Function.update r x v
inductive Cmd where
  | seq (a b : Cmd)
  | loop (x : Reg) (body : Cmd)
  | add (x y : Reg)
  | bump
  | branch (a b : Cmd)
  | load
  | op (o : Op)
  | save
deriving Repr
infixr:55 " ⋉ " => Cmd.seq
abbrev PC := List Cmd
structure Env where
  mem : Store
  grid : Grid
  out : Store
inductive S where
  | go (c : PC) (r : Bank) (e : Env) (s : Program.Code)
  | dup (c : PC) (r : Bank) (e : Env) (s : Program.Code) (x y : Reg) (k : ℕ)
  | rewind (c : PC) (r : Bank) (e : Env) (s : Program.Code) (x : Reg) (k : ℕ)
  | read (c : PC) (r : Bank) (g : Grid) (d : Store) (s : Program.Code) (f : Fetch)
  | write (c : PC) (r : Bank) (e : Env) (a : Emit)
  | choose (c : PC) (r : Bank) (m d : Store) (s : Program.Code) (a b : Cmd) (t : Test)
  | run (c : PC) (r : Bank) (e : Env) (u : Program.State)
  | rev (c : PC) (r : Bank) (e : Env) (a b : Store)
  | push (c : PC) (r : Bank) (e : Env) (a : Store)

def step : S → Option S
  | .go (.seq a b::c) r e s => some (.go (a::b::c) r e s)
  | .go (.loop x a::c) r e s =>
    match r x with
    | 0 => some (.go c r e s)
    | k+1 => some (.go (a::.loop x a::c) (put r x k) e s)
  | .go (.add x y::c) r e s => some (.dup c r e s x y 0)
  | .dup c r e s x y k =>
    match r x with
    | 0 => some (.rewind c r e s x k)
    | n+1 => some (.dup c (put (put r x n) y (r y + 1)) e s x y (k+1))
  | .rewind c r e s _ 0 => some (.go c r e s)
  | .rewind c r e s x (k+1) => some (.rewind c (put r x (r x+1)) e s x k)
  | .go (.bump::c) r e s => some (.go c (put r .ptr (r .ptr+1)) e s)
  | .go (.branch a b::c) r e s =>
    some (.choose c (put r .ptr 0) e.mem e.out s a b (.next (r .ptr) e.grid []))
  | .choose c r m d s a b t =>
    match test t with
    | some v => some (.choose c r m d s a b v)
    | none => match t with
      | .out g h => some (.go ((if h then a else b)::c) r ⟨m,g,d⟩ s)
      | _ => none
  | .go (.load::c) r e s =>
    some (.read c (put r .ptr 0) e.grid e.out s (beginRead (r .ptr) e.mem))
  | .read c r g d s f =>
    match fetch f with
    | some t => some (.read c r g d s t)
    | none => match f with
      | .out m x => some (.write c r ⟨m,g,d⟩ (fromWord x s))
      | _ => none
  | .write c r e a =>
    match emit a with
    | some b => some (.write c r e b)
    | none => match a with
      | .out s => some (.go c r e s)
      | _ => none
  | .go (.op o::c) r e s => some (.go c r e (.inr o::s))
  | .go (.save::c) r e s => some (.run c r e (.next s []))
  | .run c r e u =>
    match Program.step u with
    | some v => some (.run c r e v)
    | none => match u with
      | .done a => some (.rev c r e a [])
      | _ => none
  | .rev c r e (x::a) b => some (.rev c r e a (x::b))
  | .rev c r e [] b => some (.push c r e b)
  | .push c r e (x::a) => some (.push c r { e with out := x::e.out } a)
  | .push c r e [] => some (.go c r e [])
  | _ => none

def Runs (a : Cmd) (k : ℕ) (r : Bank) (e : Env) (s : Program.Code)
    (r' : Bank) (e' : Env) (s' : Program.Code) :=
  ∀ c, Within step k (.go (a::c) r e s) (.go c r' e' s')

variable {a b : Cmd} {k l : ℕ} {r t u : Bank} {e f g : Env} {s v z : Program.Code}
theorem Runs.mono (h : Runs a k r e s t f v) (hk : k ≤ l) : Runs a l r e s t f v :=
  fun c => (h c).mono hk
theorem Runs.seq (h : Runs a k r e s t f v) (p : Runs b l t f v u g z) :
    Runs (a ⋉ b) (k+l+1) r e s u g z :=
  fun c => .cons rfl ((h _).trans (p c))

theorem update (x y : Reg) (h : x ≠ y) (r : Bank) (i j : ℕ) :
    put (put r x i) y j = put (put r y j) x i := by
  funext a
  by_cases u : a = x
  · simp [u,put,h]
  by_cases q : a = y <;> simp [put,u,q,Ne.symm h]
end GraphRegularity.Gate.Addr
