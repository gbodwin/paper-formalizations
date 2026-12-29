import Circuit
import Program
namespace Steal.Code
open Steal.Hex Steal.Tile
variable {n : Nat} {I J : Type}
def encodeExpr (u : I → List Nat) (v : J → List Nat) : Expr I J → List Nat
| .lit val => [2,bit val]
| .inp i => 4 :: u i
| .reg j => 3 :: v j
| .neg t => 10 :: encodeExpr u v t
| .both x y => 0 :: (encodeExpr u v x ++ encodeExpr u v y)
| .either x y => 1 :: (encodeExpr u v x ++ encodeExpr u v y)
def encodeCircuit (u : I → List Nat) (v : J → List Nat) (C : Circuit I J) :=
  (C.layers.flatMap fun L => 6 :: ((L.flatMap fun (j,e) =>
    5 :: (v j ++ encodeExpr u v e)) ++ [7])) ++ (9 :: encodeExpr u v C.out)
def encodePair (u : I → List Nat) (v : J → List Nat) (xs : List I) (C : Circuit I J) :=
  (xs.flatMap fun i => 8 :: u i) ++ encodeCircuit u v C ++ encodeCircuit u v C
def tileId {Q : Hex.Board n} : Tile (Blank Q) → List Nat
| b => [0]
| r => [1]
| cell k x => [2,bit k,x.val.1.val,x.val.2.val]
def regId : Reg n → List Nat
| (z,k,x) => [bit z,bit k,x.1.val,x.2.val]
def code {Q : Hex.Board n} (e : Form Q) := encodeExpr (tileId (Q := Q)) regId e

theorem codeAny {Q : Hex.Board n} (xs : List (Cell n)) (f : Cell n → Form Q) :
    code (Expr.anyOf xs f) = (xs.flatMap fun x => 1 :: code (f x)) ++ [2,0] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 :: (code (f x) ++ code (Expr.anyOf xs f)) = _
    rw [ih]; simp

def color : Option Bool → Nat
| none => 0
| some true => 1
| some false => 2
def hexData (Q : Hex.Board n) : Table :=
  ⟨n,fun x y => color (Q (x,y)),by
    intro x y
    cases Q (x,y) with
    | none => decide
    | some z => cases z <;> decide⟩

open Prog Term
def grid (p : Prog) := loop (loop p)
theorem runGrid (p : Prog) (Q : Hex.Board n) (s : List Nat) :
    (grid p).run (hexData Q) s = (cells n).flatMap fun x =>
      p.run (hexData Q) (x.2.val :: x.1.val :: s) := by
  simp only [grid,Prog.run,cells,List.flatMap_assoc,List.flatMap_map]
  rfl
theorem flatCongr {X Y : Type} (xs : List X) (f g : X → List Y)
    (h : ∀ i, f i = g i) : xs.flatMap f = xs.flatMap g := by rw [funext h]
theorem readHex (Q : Hex.Board n) (x : Cell n) :
    (hexData Q).read x.1.val x.2.val = color (Q x) := by
  simp [Table.read,hexData,x.1.isLt,x.2.isLt]

def same := Term.eq
def plus (a b : Term) := same (inc a) b
def adjacent (a b c d : Term) :=
  disj (disj (conj (same a c) (disj (plus b d) (plus d b)))
           (conj (plus a c) (disj (same b d) (plus d b))))
       (conj (plus c a) (disj (same b d) (plus b d)))
def fromSide (z : Bool) := same (if z then idx 1 else idx 0) (const 0)
def toSide (z : Bool) := plus (if z then idx 1 else idx 0) dim
def tableEntry := read (idx 1) (idx 0)
def varToken (k : Bool) := words [const 2,const (bit k),idx 1,idx 0]
def testProg (z k : Bool) :=
  branch (same tableEntry (const 0))
    (emit (const 4) ;; varToken k)
    (words [const 2,same tableEntry (const (color (some z)))])
def row (x : Cell n) (s : List Nat) := x.2.val :: x.1.val :: s

theorem testCorrect (Q : Hex.Board n) (z k : Bool) (x : Cell n) (s : List Nat) :
    (testProg z k).run (hexData Q) (row x s) = code (test Q z k x) := by
  simp only [testProg,words,tableEntry,Prog.run,same,Term.val,row,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,readHex]
  unfold test
  by_cases h : Q x = none
  · rw [dite_eq_left h,h]; rfl
  · rw [dite_eq_right h]
    cases e : Q x with
    | none => contradiction
    | some a => cases a <;> cases z <;> rfl


def prevProg (z k : Bool) := words [const 3,const (bit z),const (bit k),idx 1,idx 0]
def anyProg (p : Prog) := grid (emit (const 1) ;; p) ;; words [const 2,const 0]
theorem anyCorrect (Q : Hex.Board n) (s : List Nat) (p : Prog) (f : Cell n → Form Q)
    (h : ∀ x, p.run (hexData Q) (row x s) = code (f x)) :
    (anyProg p).run (hexData Q) s = code (Expr.anyOf (cells n) f) := by
  unfold anyProg
  rw [Prog.run,runGrid,codeAny]
  apply congrArg (fun l => l ++ [2,0])
  apply flatCongr
  intro x
  exact congrArg (List.cons 1) (h x)

def edgeProg (z k : Bool) := emit (const 0) ;; prevProg z k ;;
  words [const 2,adjacent (idx 1) (idx 0) (idx 3) (idx 2)]
theorem edgesCorrect (Q : Hex.Board n) (z k : Bool) (y : Cell n) (s : List Nat) :
    (anyProg (edgeProg z k)).run (hexData Q) (row y s) =
      code (Q := Q) (Expr.anyOf (cells n) fun x =>
        Expr.both (.reg (z,k,x)) (.lit (edge x y))) := by
  apply anyCorrect
  intro x
  simp [edgeProg,prevProg,words,Prog.run,Term.val,adjacent,same,plus,
    code,encodeExpr,regId,edge,row]

def goalProg (z k : Bool) :=
  anyProg (words [const 0,const 2,toSide z] ;; prevProg z k)
theorem goalCorrect (Q : Hex.Board n) (z k : Bool) (s : List Nat) :
    (goalProg z k).run (hexData Q) s = code (goal Q z k) := by
  apply anyCorrect
  intro x
  cases z <;> rfl
end Steal.Code
