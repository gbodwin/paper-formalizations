import ScalarEndpoints
import RoundDriver
import GateSigned
namespace GraphRegularity.Gate.Addr
open Machine
abbrev Grid := Occ.Stack.Tape
inductive Test where
  | next (k : ℕ) (u r : Grid)
  | back (u r : Grid) (b : Bool)
  | out (u : Grid) (b : Bool)
deriving Repr
def test : Test → Option Test
  | .next (k+1) (v::u) r => some (.next k u (v::r))
  | .next 0 (some b::u) r => some (.back (some b::u) r b)
  | .back u (v::r) b => some (.back (v::u) r b)
  | .back u [] b => some (.out u b)
  | _ => none
theorem back (u r : Grid) (b : Bool) :
    Trace test (r.length+1) (.back u r b) (.out (r.reverse ++ u) b) := by
  induction r generalizing u with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem seek (l r t : Grid) (b : Bool) :
    Trace test (l.length+1) (.next l.length (l ++ some b::t) r)
      (.back (some b::t) (l.reverse ++ r) b) := by
  induction l generalizing r with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem probe (l t : Grid) (b : Bool) :
    Trace test (l.length+1+(l.length+1)) (.next l.length (l ++ some b::t) [])
      (.out (l ++ some b::t) b) := by
  have h := seek l [] t b
  have g := back (some b::t) l.reverse b
  rw [List.append_nil] at h
  rw [List.reverse_reverse,List.length_reverse] at g
  exact h.trans g

inductive Emit where
  | flip (z : Bool) (p q : Tape) (a : Store) (s : Program.Code)
  | move (z : Bool) (a : Store) (s : Program.Code)
  | out (s : Program.Code)
deriving Repr
def emit : Emit → Option Emit
  | .flip z (x::p) (y::q) a s => some (.flip z p q (.inr (x,y)::a) s)
  | .flip z [] [] a s => some (.move z a s)
  | .move z (x::a) s => some (.move z a (.inl x::s))
  | .move z [] s => some (.out (.inl (.inl z)::s))
  | _ => none
def fromWord (x : Word) (s : Program.Code) := Emit.flip x.neg x.num x.den [] s
theorem flip (z : Bool) (w x y : ℕ) (p q : Tape) (a : Store) (s : Program.Code) :
    Trace emit w (.flip z ((bits w x).reverse ++ p) ((bits w y).reverse ++ q) a s)
      (.flip z p q (digits w x y ++ a) s) := by
  induction w generalizing x y p q with
  | zero => exact .refl _
  | succ w ih =>
    simp only [digits,bits,List.cons_append,List.reverse_cons,List.append_assoc]
    exact (ih _ _ _ _).trans (.cons rfl (.refl _))
theorem move (z : Bool) (a : Store) (s : Program.Code) :
    Trace emit (a.length+1) (.move z a s)
      (.out (.inl (.inl z)::(Program.push a.reverse ++ s))) := by
  induction a generalizing s with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [Program.push,List.length_cons,List.reverse_cons,List.map_append,List.append_assoc]
    exact .cons rfl (ih _)
theorem output (x : ℚ) (w : ℕ) (s : Program.Code) :
    Trace emit (w+(w+1+1)) (fromWord (word w x) s)
      (.out (Program.code w (.lit x) ++ s)) := by
  have a := flip (decide (x.num < 0)) w x.num.natAbs x.den [] [] [] s
  have b := move (decide (x.num < 0)) (digits w x.num.natAbs x.den) s
  simp only [List.append_nil] at a
  rw [digits_length] at b
  simp only [Program.code,record,List.reverse_append,List.reverse_singleton,Program.push,
    List.map_cons,List.cons_append]
  exact a.trans (.cons rfl b)
end GraphRegularity.Gate.Addr
