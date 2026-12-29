import TrialMasks
namespace GraphRegularity.Gate.Trial.Unary
open Machine Addr
def bank (x y : ℕ) := put (fresh y) .i x
def operator (p : Bool) := if p then Addr.scale .i else Cmd.add .i .ptr ⋉ Cmd.add .size .ptr
def answer (p : Bool) (x y : ℕ) := if p then x*y else x+y
def applyCost (p : Bool) (x y : ℕ) :=
  if p then scaleTime y x else addCost x+addCost y+1
def compute (p : Bool) : Box (ℕ × ℕ) (ℕ × ℕ × ℕ) where
  S := S
  start a := .go [operator p] (bank a.1 a.2) ⟨[],[],[]⟩ []
  step := Addr.step
  out
    | .go [] r _ [] => some (r .i,r .size,r .ptr)
    | _ => none
theorem computeT (p : Bool) (x y : ℕ) :
    (compute p).Runs (applyCost p x y) (x,y) (x,y,answer p x y) := by
  have a : Offset (bank x y) (operator p) (applyCost p x y) (answer p x y) := by
    cases p
    · exact (plus _ .i (by decide)).seq (plus _ .size (by decide))
    · exact scaled _ .i (by decide) (by decide) rfl
  have v := a ⟨[],[],[]⟩ [] 0 []
  rw [show put (bank x y) .ptr 0 = bank x y from Function.update_eq_self _ _,zero_add] at v
  exact ⟨_,v,rfl,rfl⟩
def op (p : Bool) : Box (ℕ × ℕ) ℕ :=
  compute p ▷▷ drainN.route id (fun _ a => a) ▷▷ drainN.route id (fun _ z => z)
def opCost (p : Bool) (x y : ℕ) := Box.join (applyCost p x y) (Box.join x y)
theorem opT (p : Bool) (x y : ℕ) : (op p).Runs (opCost p x y) (x,y) (answer p x y) := by
  unfold op
  refine (computeT p x y).seqT (Box.Runs.seqT (y:=(y,answer p x y)) ?_ ?_)
  · apply Box.wiring _ _ _ (y,answer p x y) (drainNT x) <;> rfl
  · apply Box.wiring _ _ _ (answer p x y) (drainNT y) <;> rfl
end GraphRegularity.Gate.Trial.Unary
