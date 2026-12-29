import TrialRuntime
import TreeSixteen
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
inductive Packet where
  | read (half : Bool) (src tmp out : Grid)
  | push (src tmp out : Grid)
  | done (out : Grid)
def unpack : Box Grid Grid where
  S := Packet
  start a := .read false a [] []
  step

    | .read b (some x::a) t out => some (.read b a (some x::t) out)
    | .read false (none::a) t out => some (.read true a (none::t) out)
    | .read true (none::a) t out => some (.push a (none::t) out)
    | .push a (x::t) out => some (.push a t (x::out))
    | .push a [] out => some (.read false a [] out)
    | .read false [] [] out => some (.done out)
    | _ => none
  out
    | .done out => some out
    | _ => none
theorem takeRow (b : Bool) (l : Tape) (s t y : Grid) :
    Within unpack.step (l.length+1) (Packet.read b (Gate.row l ++ s) t y)
      (if b then .push s ((Gate.row l).reverse++t) y
       else .read true s ((Gate.row l).reverse++t) y) := by
  induction l generalizing t with
  | nil => cases b <;> exact .one rfl
  | cons x l ih =>
    rw [show Gate.row (x::l)=some x::Gate.row l from rfl,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    exact .cons rfl (ih _)
theorem emit (a t y : Grid) :
    Within unpack.step (t.length+1) (Packet.push a t y)
      (.read false a [] (t.reverse++y)) := by
  induction t generalizing y with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
def packetTime (n : ℕ) := n+1+(n+1)+(n+1+(n+1)+1)
theorem packet (C : Cut (Fin n)) (s y : Grid) :
    Within unpack.step (packetTime n) (Packet.read false (reply C++s) [] y)
      (.read false s [] (reply C++y)) := by
  let a := (List.finRange n).map C.1
  let b := (List.finRange n).map C.2
  have e : reply C=Gate.row a++Gate.row b := by
    simp [reply,Occ.Stack.Tr.packed,Occ.Stack.weakFields,Occ.Stack.tape,a,b];rfl
  have u := takeRow false a (Gate.row b++s) [] y
  have v := takeRow true b s (Gate.row a).reverse y
  have t := emit s (reply C).reverse y
  rw [List.length_reverse,glen,List.reverse_reverse,e,List.reverse_append] at t
  simp only [Bool.false_eq_true,↓reduceIte,List.append_nil,show a.length=n by simp [a]] at u
  simp only [↓reduceIte,show b.length=n by simp [b]] at v
  rw [e,List.append_assoc]
  exact (u.trans v).trans t
end GraphRegularity.Gate.Trial.Handoff
