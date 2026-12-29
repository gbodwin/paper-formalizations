import PartService
import CompactSelect
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
open Growth Unary
def plan : Plan := Unary.size (2*(Unary.dim*(Unary.dim+1))+2*Unary.dim+4) (Unary.bound+Unary.factor)+1
theorem planG : Good plan :=
  Growth.plus (sizeG (Growth.plus (Growth.plus (times (num 2) (times goodDim (Growth.plus goodDim (num 1))))
    (times (num 2) goodDim)) (num 4)) (Growth.plus goodBound goodFactor)) (num 1)
abbrev Source := Unary.Params × Store × Store
abbrev Deck := ℕ × ℕ × Store × Store
def prepare : Box Source Deck :=
  plan.run.route id (fun ((n,b,t),w) y => (b,t,n,w,y)) ▷▷
    drainN.route id (fun _ y => y) ▷▷ drainN.route id (fun _ y => y)
def time (n b D : ℕ) := Box.join (plan.ticks (n,b,D)) (Box.join b D)
def input (b : ℕ) (A : QMat n) (d : Fin n → ℕ) : Source :=
  ((n,b,W d),Compact.pack (Compact.prices d),Compact.pack (Compact.matrix A))
theorem prepareT (b : ℕ) (A : QMat n) (d : Fin n → ℕ) :
    let y := (Compact.pack (Compact.prices d),Compact.pack (Compact.matrix A))
    let w := Select.precision n b (W d)
    prepare.Runs (time n b (W d)) (input b A d) (n,w,y) := by
  intro y w
  unfold prepare
  refine Box.Runs.seqT (y:=(b,W d,n,w,y)) ?_ (Box.Runs.seqT (y:=(W d,n,w,y)) ?_ ?_)
  · apply Box.wiring _ _ _ y (plan.proof (n,b,W d)) <;> rfl
  · apply Box.wiring _ _ _ (W d,n,w,y) (drainNT b) <;> rfl
  · apply Box.wiring _ _ _ (n,w,y) (drainNT (W d)) <;> rfl
end GraphRegularity.Gate.Trial.Partition.Linear
