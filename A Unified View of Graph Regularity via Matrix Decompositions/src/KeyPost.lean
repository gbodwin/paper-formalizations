import KeyLeaf
import KeyPile
namespace GraphRegularity.Gate.Key.Post
open Pile Machine
inductive Token where
  | leaf | fork | bit | sep
abbrev Prog := List Token
variable {n : ℕ}
def unary (k : ℕ) : Prog := List.replicate k .bit ++ [.sep]
def code : Dynamic.Tree (Fin n) → Prog
  | .leaf i => .leaf :: (unary n ++ unary i.val)
  | .fork s t => code s ++ code t ++ [.fork]
def nodes : Dynamic.Tree (Fin n) → ℕ
  | .leaf _ => 1
  | .fork s t => nodes s + nodes t + 1
theorem size (t : Dynamic.Tree (Fin n)) (h : Dynamic.Valid t) :
    nodes t + 1 = 2 * (Dynamic.nodes t).card := by
  induction t with
  | leaf i => simp [nodes,Dynamic.nodes]
  | fork s t a b =>
    rw [nodes,Dynamic.nodes]
    let _ : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
    have hc := Finset.card_union_of_disjoint h.2.2
    rw [show nodes s + nodes t + 1 + 1 = nodes s + 1 + (nodes t + 1) by omega,a h.1,b h.2.1, ← Nat.mul_add]
    exact congrArg (2 * ·) hc.symm
inductive State where
  | next (a : Addr.Bank) (m : Store) (g : Rows) (p : Prog) (s : Stack)
  | parse (a : Addr.Bank) (m : Store) (g : Rows) (p : Prog) (s : Stack) (i : Option ℕ) (j : ℕ)
  | base (a : Addr.Bank) (m : Store) (g : Rows) (p : Prog) (s : Stack) (z : Leaf.State)
  | right (a : Addr.Bank) (m : Store) (g : Rows) (p : Prog) (x : Move)
  | left (a : Addr.Bank) (m : Store) (g : Rows) (p : Prog) (d : Rows) (x : Move)
  | join (p : Prog) (s : Stack) (z : Fork.State)
  | put (a : Addr.Bank) (m : Store) (g : Rows) (p : Prog) (x : Move)
def step : State → Option State
  | .next a m g (.leaf::p) s => some (.parse a m g p s none 0)
  | .next a m g (.fork::p) s => some (.right a m g p (.pop s []))
  | .parse a m g (.bit::p) s i j => some (.parse a m g p s i (j+1))
  | .parse a m g (.sep::p) s none j => some (.parse a m g p s (some j) 0)
  | .parse a m g (.sep::p) s (some i) j => some (.base a m g p s (.make (.make i j false [] 0)))
  | .base a m g p s z =>
    match Leaf.step z with
    | some u => some (.base a m g p s u)
    | none => match z with
      | .done l => some (.put a m g p (.push l (none::s)))
      | _ => none
  | .right a m g p x =>
    match Pile.step x with
    | some y => some (.right a m g p y)
    | none => match x with
      | .down s d => some (.left a m g p d (.pop s []))
      | _ => none
  | .left a m g p d x =>
    match Pile.step x with
    | some y => some (.left a m g p d y)
    | none => match x with
      | .down s l => some (.join p s (.unite a m g l d []))
      | _ => none
  | .join p s z =>
    match Fork.step z with
    | some u => some (.join p s u)
    | none => match z with
      | .done a m g l => some (.put a m g p (.push l (none::s)))
      | _ => none
  | .put a m g p x =>
    match Pile.step x with
    | some y => some (.put a m g p y)
    | none => match x with
      | .up s => some (.next a m g p s)
      | _ => none
  | _ => none
end GraphRegularity.Gate.Key.Post
