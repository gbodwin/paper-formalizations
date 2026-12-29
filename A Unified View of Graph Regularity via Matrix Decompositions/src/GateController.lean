import GateFetch
import GateMultiply
namespace GraphRegularity.Gate

inductive Device where
  | first (j : ℕ) (s : Fetch)
  | second (a : Word) (s : Fetch)
  | left (d : Store) (i j : Bool) (x y : Tape) (s : MulState)
  | right (d : Store) (i j : Bool) (p : Tape) (s : MulState)
  | cmp (d : Store) (i j c : Bool) (p q : Tape)
  | done (d : Store) (answer : Bool)
deriving Repr

def answer (i j c : Bool) := if i = j then c else i
def nextBit (c i j : Bool) := if i = j then c else j

/-- All arguments moved between phases are unchanged stack handles.
Only the active subroutine reads its scratch tapes. -/
def step : Device → Option Device
  | .first j s =>
    match fetch s with
    | some t => some (.first j t)
    | none => match s with
      | .out d a => some (.second a (beginRead j d))
      | _ => none
  | .second a s =>
    match fetch s with
    | some t => some (.second a t)
    | none => match s with
      | .out d b => some (.left d a.neg b.neg b.num a.den (startMul a.num b.den))
      | _ => none
  | .left d i j x y s =>
    match mulStep s with
    | some t => some (.left d i j x y t)
    | none => match s with
      | .out p => some (.right d i j p (startMul x y))
      | _ => none
  | .right d i j p s =>
    match mulStep s with
    | some t => some (.right d i j p t)
    | none => match s with
      | .out q => some (if i then .cmp d i j true q p else .cmp d i j true p q)
      | _ => none
  | .cmp d i j c (a::p) (b::q) => some (.cmp d i j (nextBit c a b) p q)
  | .cmp d i j c [] [] => some (.done d (answer i j c))
  | _ => none

def start (d : Store) (i j : ℕ) := Device.first j (beginRead i d)

theorem bitRule (a b c : Bool) (x y : ℕ) :
    decide (x + (if nextBit c a b then 0 else 1) ≤ y) =
    decide (a.toNat + 2*x + (if c then 0 else 1) ≤ b.toNat + 2*y) := by
  cases a <;> cases b <;> cases c <;> apply decide_eq_decide.mpr <;>
    simp [nextBit] <;> omega

theorem cmpTrace (d : Store) (i j c : Bool) (p q : Tape) (e : p.length = q.length) :
    Trace step (p.length+1) (.cmp d i j c p q)
      (.done d (answer i j (decide (val p + (if c then 0 else 1) ≤ val q)))) := by
  induction p generalizing c q with
  | nil =>
    cases q <;> simp at e
    cases c <;> exact .cons rfl (.refl _)
  | cons a p ih =>
    cases q with
    | nil => simp at e
    | cons b q =>
      rw [val,val,← bitRule]
      exact .cons rfl (ih _ _ (by simpa using e))

theorem cmpSigned (d : Store) (i j : Bool) (p q : Tape) (e : p.length = q.length) :
    Trace step (p.length+1) (if i then .cmp d i j true q p else .cmp d i j true p q)
      (.done d (answer i j (if i then decide (val q ≤ val p) else decide (val p ≤ val q)))) := by
  cases i
  · simpa using cmpTrace d false j true p q e
  · simpa [e] using cmpTrace d true j true q p e.symm

end GraphRegularity.Gate
