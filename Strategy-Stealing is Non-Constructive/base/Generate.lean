import Serialize
import Poset
namespace Steal.Code
open Hex Prog Term
variable {n : Nat}
def assignment (z k : Bool) :=
  words [const 5,const (bit z),const (bit k),idx 1,idx 0,const 1] ;;
  prevProg z k ;; emit (const 0) ;; testProg z k ;;
  words [const 1,const 2,fromSide z] ;; anyProg (edgeProg z k)
def entry (Q : Hex.Board n) (j : Reg n) := 5 :: (regId j ++ code (update Q j))
theorem assignCorrect (Q : Hex.Board n) (z k : Bool) (y : Cell n) (s : List Nat) :
    (assignment z k).run (hexData Q) (row y s) = entry Q (z,k,y) := by
  unfold assignment
  simp only [Prog.run,testCorrect,edgesCorrect]
  cases z <;> rfl

def layerProg := emit (const 6) ;; grid (assignment true true ;; assignment true false ;;
  assignment false true ;; assignment false false) ;; emit (const 7)
def layerCode (Q : Hex.Board n) := 6 :: (((registers n).flatMap (entry Q)) ++ [7])
theorem layerCorrect (Q : Hex.Board n) (s : List Nat) :
    layerProg.run (hexData Q) s = layerCode Q := by
  unfold layerProg layerCode registers
  rw [Prog.run,Prog.run,Prog.run,runGrid,List.flatMap_assoc]
  apply congrArg (fun xs => 6 :: (xs ++ [7]))
  apply flatCongr
  intro x
  change Prog.run _ (row x s) _ = _
  rw [Prog.run,Prog.run,Prog.run,assignCorrect,assignCorrect,assignCorrect,assignCorrect]
  simp

def outProg :=
  words [const 9,const 1,const 0,const 4,const 1,const 4,const 0,
         const 1,const 0,const 4,const 1,const 1] ;;
  goalProg true true ;; goalProg true false ;;
  words [const 0,const 4,const 0,const 0] ;;
  goalProg false true ;; goalProg false false
theorem outCorrect (Q : Hex.Board n) (s : List Nat) :
    outProg.run (hexData Q) s = 9 :: code (output Q) := by
  unfold outProg
  simp only [Prog.run,goalCorrect]
  simp only [code,output,encodeExpr,tileId,List.append_assoc,List.cons_append,List.nil_append]
  rfl

def circuitProg := grid layerProg ;; outProg
theorem circuitCorrect (Q : Hex.Board n) (s : List Nat) :
    circuitProg.run (hexData Q) s = encodeCircuit tileId regId (build Q) := by
  unfold circuitProg encodeCircuit build layer
  rw [Prog.run,runGrid,outCorrect]
  apply congrArg (fun l => l ++ (9 :: code (output Q)))
  simp only [layerCorrect]
  change (cells n).flatMap (fun _ => layerCode Q) =
    (List.replicate (n*n) _).flatMap _
  rw [← lenCells]
  generalize cells n = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,List.flatMap_cons,List.flatMap_cons,ih]
    rw [List.flatMap_map]
    rfl

def blanksProg (k : Bool) := grid (branch (same tableEntry (const 0))
    (emit (const 8) ;; varToken k) empty)
theorem blanksCorrect (Q : Hex.Board n) (k : Bool) (s : List Nat) :
    (blanksProg k).run (hexData Q) s =
      ((blanks Q).map (Tile.cell k)).flatMap fun i => 8 :: tileId i := by
  unfold blanksProg blanks
  rw [runGrid]
  generalize cells n = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filterMap_cons,ih]
    simp only [tableEntry,Prog.run,same,Term.val,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,readHex]
    by_cases h : Q x = none
    · rw [dite_eq_left h,h]; rfl
    · rw [dite_eq_right h]
      cases e : Q x with
      | none => contradiction
      | some z => cases z <;> rfl

def hexProg := words [const 8,const 1,const 8,const 0] ;; blanksProg false ;;
  blanksProg true ;; circuitProg ;; circuitProg
theorem hexCorrect (Q : Hex.Board n) :
    hexProg.run (hexData Q) [] = encodePair tileId regId (inputs Q) (build Q) := by
  unfold hexProg encodePair inputs
  simp only [Prog.run,blanksCorrect,circuitCorrect,List.flatMap_append,List.flatMap_cons,
    List.append_assoc,List.cons_append]
  rfl

open Steal.Order
def posetData (P : Order (Fin n)) : Table :=
  ⟨n,fun x y => bit (P.le x y),fun x y => by unfold bit; split <;> decide⟩
def elements (n : Nat) := none :: (List.finRange n).map some
def matrix {X : Type} (xs : List X) (P : Order X) :=
  xs.flatMap fun x => xs.map fun y => bit (P.le x y)
def posetProg := emit (inc dim) ;; emit (const 1) ;; loop (emit (const 1)) ;;
  loop (emit (const 0) ;; loop (emit tableEntry))
theorem posetCorrect (P : Order (Fin n)) :
    posetProg.run (posetData P) [] =
      (n+1) :: matrix (elements n) (bottom P) := by
  have rd (i j : Fin n) : (posetData P).read i.val j.val = bit (P.le i j) := by
    simp [Table.read,posetData]
  unfold posetProg matrix elements
  simp only [Prog.run,tableEntry,Term.val,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,List.flatMap_cons,List.map_cons,List.map_map,List.flatMap_map,
    List.cons_append,List.nil_append]
  change (n+1) :: 1 :: (((List.finRange n).flatMap fun _ => [1]) ++
    ((List.finRange n).flatMap fun i => 0 :: ((List.finRange n).flatMap fun j =>
    [(posetData P).read i.val j.val]))) = _
  have flat (f : Fin n → Nat) : ∀ xs : List (Fin n), (xs.flatMap fun i => [f i]) = xs.map f := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [rd,flat]
  rfl

theorem matrixSize {X : Type} (xs : List X) (P : Order X) :
    (matrix xs P).length = xs.length*xs.length := by
  unfold matrix
  suffices ∀ ys : List X, (ys.flatMap fun x =>
      xs.map fun y => bit (P.le x y)).length = ys.length * xs.length by exact this xs
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih => rw [List.flatMap_cons,List.length_append,List.length_map,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]
end Steal.Code
