import TrialRow
import TrialIterate
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n b j k U : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {z : DistQ n} {τ : ℚ}
abbrev Seed := ℕ × Store × Store × Store
def startRows : Box Seed Frame :=
  (exec (tile (Orbit.read 0))).route
    (fun (n,h,z,a) => ((n,h,[],[]),(z,a)))
    (fun (n,h,_,f) (z,a) => ((n,h,z,a,f),[],[]))
theorem startRowsT (n b j : ℕ) (A : MatrixQ n) (τ : ℚ) (q : OracleQ n) (z : DistQ n) :
    let w := precision n b
    startRows.Runs (blankCost n w) (n,header w n j τ,vcode w z,mcode w A) (frame w j A τ q z 0) := by
  intro w
  unfold startRows
  apply Box.wiring _ _ _ (vcode w z,mcode w A) (blank n b j τ) <;> rfl
def buildRows (o : Weak.Port α) : Box (Seed × ℕ) (ℕ × Frame) :=
  startRows.route id (fun f r => (r,f)) ▷▷ (applyRow o).repeatK
def rowsCost (n w U r : ℕ) := Box.join (blankCost n w) (Box.repeatTime r (rowCost n w U))
theorem rowsT [NeZero n] (ho : Weak.Contract o q (width n b j) (level n b j) U)
    (hc : WL.Room n k b) (ha : WL.Sized b A) (ht : Bits k (τ:ℝ))
    (hz : WL.Sized b z) (r : ℕ) (hr : r ≤ n^2) :
    let w := width n b j
    (buildRows o).Runs (rowsCost n w U r)
      ((n,header w n j τ,vcode w z,mcode w A),r) (r,frame w j A τ q z r) := by
  intro w
  have u := Box.repeatT (r:=r) (frame w j A τ q z)
    (fun i hi => rowT ho hc ha ht hz i (by omega))
  unfold buildRows
  refine Box.Runs.seqT ?_ u
  apply Box.wiring _ _ _ r (startRowsT n (level n b j) j A τ q z) <;> rfl
end GraphRegularity.Gate.Trial
