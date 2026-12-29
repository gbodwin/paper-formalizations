import TrialHistory
import TrialInspect
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
abbrev Frame := (ℕ × Store × Store × Store × Store) × Grid × Store
variable {α : Type} {n b j k U : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {z : DistQ n} {τ : ℚ}
def applyRow (o : Weak.Port α) : Box Frame Frame :=
  (inspectR o).carry (Grid × Store) ▷▷ install.route
    (fun ((n,h,z,a,f,g,_,c),i,d) => ((n,h,f,g,c,i,d),(z,a)))
    (fun (n,h,f,i,d) (z,a) => ((n,h,z,a,f),i,d))
def rowCost (n w U : ℕ) := Box.join (inspectRCost n w U) (installCost n w)
def frame (w j : ℕ) (A : MatrixQ n) (τ : ℚ) (q : OracleQ n) (z : DistQ n) (r : ℕ) : Frame :=
  let D := prefixQ A τ q z r
  ((n,header w n j τ,vcode w z,mcode w A,mcode w D.F),masks D,coeffs w D)
theorem rowT [NeZero n] (ho : Weak.Contract o q (width n b j) (level n b j) U)
    (hc : WL.Room n k b) (ha : WL.Sized b A) (ht : Bits k (τ:ℝ))
    (hz : WL.Sized b z) (r : ℕ) (hr : r ≤ n^2) :
    let w := width n b j
    (applyRow o).Runs (rowCost n w U) (frame w j A τ q z r) (frame w j A τ q z (r+1)) := by
  intro w
  let D := prefixQ A τ q z r
  let M := resid A z D.F
  let C := q M
  let v := read M C
  let i := masks D
  let d := coeffs w D
  have hf := (WL.prefix_size ht A q z r).mono (hc.fit hr)
  have p := inspectRT ho hc.hn ha (ht.mono ((Nat.le_add_right k 4).trans hc.hk)) hz hf
  have l := large n b j
  have t := installT (hf.mono l) ((WL.coeff_bits ht v).mono (hc.hk.trans l)) C j τ i d
  unfold applyRow
  apply Box.Runs.seqT (p.keep (i,d))
  apply Box.wiring _ _ _ (vcode w z,mcode w A) t
  · rfl
  · simp only [frame,masks,coeffs,prefixQ,store_eq,residView,pushHist];rfl
end GraphRegularity.Gate.Trial
