import LinkMultiple
import LinkReadGrid
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Model

def computeGrid : Box (ℕ × ℕ × Store) ℕ :=
  widen.route (fun (w,t,u) => ((4,w,t,u),())) (fun (k,z,m) _ => (z,k,m)) ▷▷
  drainN.route id (fun _ y => y) ▷▷ read ▷▷
  (wipe Symbol).route id (fun _ d => d)
def calcCost (w t d : ℕ) :=
  let z := target 4 w t
  Box.join (widenCost 4 w t) (Box.join z (Box.join (readCost z d) ((4+3)*(z+1))))
theorem calcT {p : Params} (h : Legal 4 w p.row) (t : ℕ) :
    let d := 1+⌊p.ratio t⌋₊
    computeGrid.Runs (calcCost w t d) (w,t,vcode w p.row) d := by
  intro d
  let z := target 4 w t
  let m := Balanced.Buffer.buf z t p.row
  have l : m.length=(4+3)*(z+1) := by
    rw [show m=table z (Balanced.Buffer.data t p.row) by rfl,table_length]
    rfl
  unfold computeGrid
  refine Box.Runs.seqT (y:=(z,4,m)) ?_ (Box.Runs.seqT (y:=(4,m)) ?_ ((readT h t).seqT ?_))
  · apply Box.wiring _ _ _ () (widenT h t) <;> rfl
  · apply Box.wiring _ _ _ (4,m) (drainNT z) <;> rfl
  · rw [←l]
    apply Box.wiring _ _ _ d (wipeT m) <;> rfl
def resolution : Box (ℕ × ℕ × ℕ × Store) (ℕ × ℕ × ℕ × ℕ) :=
  compute.route (fun (n,r,w,u) => ((n,r),(w,u))) (fun (n,r,t) (w,u) => (w,t,u,n,r)) ▷▷
  double.route id (fun (w,a) (t,u,n,r) => ((a,t,u),n,r,w)) ▷▷
  computeGrid.route id (fun d (n,r,w) => (n,r,w,d))
def resolutionCost (n r w d : ℕ) :=
  Box.join (computation n r) (Box.join (addCost w) (calcCost w (multiplier n r) d))
theorem resolutionT {p : Params} (h : Legal 4 w p.row) (n : ℕ) [NeZero n] (r : ℕ) :
    resolution.Runs (resolutionCost n r w (cells p n r)) (n,r,w,vcode w p.row) (n,r,w,cells p n r) := by
  let t := multiplier n r
  let u := vcode w p.row
  unfold resolution
  refine Box.Runs.seqT (y:=(w,t,u,n,r)) ?_ (Box.Runs.seqT (y:=((w,t,u),n,r,w)) ?_ ?_)
  · apply Box.wiring _ _ _ (w,u) (computeT n r) <;> rfl
  · apply Box.wiring _ _ _ (t,u,n,r) (doubleT w) <;> rfl
  · apply Box.wiring _ _ _ (n,r,w) (calcT h t) <;> rfl
end Model
end GraphRegularity.Gate.Trial.Handoff
