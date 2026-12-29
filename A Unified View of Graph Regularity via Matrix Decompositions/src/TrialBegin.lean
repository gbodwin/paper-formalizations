import TrialPlay
import TrialPrefix
import TrialTest
import TrialSucceed
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n b j k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def openPlay : Box Live ((Seed × ℕ) × Store) :=
  tryPlay.route (fun (r,n,h,a,x) => ((n,h,x),(a,r)))
    (fun (n,h,x,z) (a,r) => (((n,h,z,a),r),x))
def closePlay (o : Weak.Port α) : Box ((ℕ × Frame) × Store) (Bool × Pending) :=
  (testR o).route (fun ((r,m,i,d),x) => (m,(r,i,d,x)))
    (fun (n,h,z,a,f,b) (r,i,d,x) => (b,r,n,h,a,x,z,f,i,d))
def beginPass (o : Weak.Port α) := openPlay ▷▷ (buildRows o).carry Store ▷▷ closePlay o
def beginCost (n w U r : ℕ) := Box.join (tryPlayCost n w) (Box.join (rowsCost n w U r) (testRCost n w U))
theorem beginT [NeZero n] (ho : Weak.Contract o q (width n b j) (level n b j) U)
    (hc : WL.Room n k b) (ha : WL.Sized b A) (ht : Bits k (τ:ℝ))
    (hx : WL.Scores s x) (hs : s ≤ b) (hz : WL.Sized b (playQ x)) (hr : r ≤ n^2) :
    let w := width n b j
    let z := playQ x
    let D := prefixQ A τ q z r
    (beginPass o).Runs (beginCost n w U r) (live w j r τ A x)
      (accepted A τ q z D.F,pending w j τ A x z D) := by
  intro w z D
  have l := large n b j
  have u := tryPlayT (hc.hn.trans l) hx (hs.trans l) j τ
  have g := (rowsT ho hc ha ht hz r hr).keep (vcode w x)
  have hf := (WL.prefix_size ht A q z r).mono (hc.fit hr)
  have c := testRT ho hc.hn ha (ht.mono ((Nat.le_add_right k 4).trans hc.hk)) hz hf
  unfold beginPass
  refine Box.Runs.seqT ?_ (g.seqT ?_)
  · unfold openPlay
    apply Box.wiring _ _ _ (mcode w A,r) u <;> rfl
  · unfold closePlay
    apply Box.wiring _ _ _ (r,masks D,coeffs w D,vcode w x) c <;> rfl
end GraphRegularity.Gate.Trial
