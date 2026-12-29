import LinkPad
import LinkRange
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
def room (w D : ℕ) := w+D
def target (n w D : ℕ) := Key.width n (room w D)
open Unary in
def spec : Plan := Unary.size (dim+1+dim+1) (Unary.bound+Unary.factor)+1
def extend : Box (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ) :=
  spec.run.route (fun x => (x,())) (fun ((n,w,d),z) _ => (w,n,d,z)) ▷▷
    drainN.route id (fun _ y => y)
def extendCost (n w D : ℕ) := Box.join (spec.ticks (n,w,D)) w
theorem extendT (n w D : ℕ) :
    extend.Runs (extendCost n w D) (n,w,D) (n,D,target n w D) := by
  unfold extend
  refine Box.Runs.seqT (y:=(w,n,D,target n w D)) ?_ ?_
  · apply Box.wiring _ _ _ () (spec.proof (n,w,D)) <;> rfl
  · apply Box.wiring _ _ _ (n,D,target n w D) (drainNT w) <;> rfl
def encode := double.route (fun d => (d,())) (fun (a,b) _ => (a+1,b)) ▷▷ binary
def encodeCost (D : ℕ) := Box.join (addCost D) (binaryTime (D+1) D)
theorem encodeT (D : ℕ) : encode.Runs (encodeCost D) D (Pad.gridCode D) := by
  unfold encode
  refine Box.Runs.seqT ?_ (binaryT (D+1) D ((Nat.lt_succ_self D).trans (Nat.lt_two_pow_self)))
  apply Box.wiring _ _ _ () (doubleT D) <;> rfl
theorem input {v : DistQ n} (h : Legal n w v) (D : ℕ) : Key.Input (room w D) D v :=
  ⟨h.size.mono (Nat.le_add_right _ _),h.nn,Nat.le_add_left _ _⟩
end GraphRegularity.Gate.Trial.Handoff
