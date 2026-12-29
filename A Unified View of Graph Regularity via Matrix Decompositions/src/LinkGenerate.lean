import LinkPrefix
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Exhaust
def more : Box Rows Rows :=
  (copy (Option Bool)).route (fun t => ((t,[]),())) (fun y _ => y) ▷▷
    (prepend true).carry Rows ▷▷
    (prepend false).route (fun (x,y) => (y,x)) (fun y x => (x,y)) ▷▷ move (Option Bool)
def moreCost (n : ℕ) :=
  let t := Copy.time (span n)
  Box.join t (Box.join t (Box.join t t))
theorem moreT {i : ℕ} (h : i < n) : more.Runs (moreCost n) (block i) (block (i+1)) := by
  let t := Copy.time (span n)
  have h₁ : Copy.time (block i).length ≤ t := by
    rw [blockLen];unfold t Copy.time span;gcongr
  have h₂ (b : Bool) : Copy.time (grow b (strings i)).length ≤ t := by
    rw [growLen,total,←block,blockLen]
    have e : 2^i+span i ≤ span n := by
      unfold span
      rw [add_comm,←Nat.mul_succ]
      gcongr;omega
    unfold t Copy.time;gcongr
  let x := grow true (strings i)
  let y := grow false (strings i)
  rw [unfoldBlock,more]
  refine Box.Runs.seqT (y:=(block i,block i)) ?_ (((prependT true (strings i)).mono (h₂ true) |>.keep
    (block i)).seqT (Box.Runs.seqT (y:=(x,y)) ?_ ((moveT x y).mono (h₂ true))))
  · apply Box.wiring _ _ _ () ((cloneT (block i)).mono h₁) <;> rfl
  · apply Box.wiring _ _ _ x ((prependT false (strings i)).mono (h₂ false)) <;> rfl
def generate : Box ℕ (ℕ × Rows) :=
  more.repeatK.route (fun n => ((n,[none]),())) (fun y _ => y)
def buildCost (n : ℕ) := Box.repeatTime n (moreCost n)
theorem generateT (n : ℕ) :
    generate.Runs (buildCost n) n (n,Pool.input (Key.vs n) (TableRun.allSides (Key.vs n))) := by
  rw [←blockEq,generate]
  apply Box.wiring _ _ _ () (Box.repeatT block (fun i hi => moreT (n:=n) (i:=i) hi)) <;> rfl
end Exhaust
end GraphRegularity.Gate.Trial.Handoff
