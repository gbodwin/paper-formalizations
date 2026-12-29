import TrialSeek
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def beginSearch : Box Base (ℕ × Task) :=
  (count false).route (fun (n,h,a) => ((n,h),a)) (fun (n,h,t) a => (t,1,n,h,a))
def searchList (o : Weak.Port α) := beginSearch ▷▷ (lengthPass o).search
def searchTime (n k κ U : ℕ) := Box.join (countCost n (wd n k κ) (n^2))
  (Box.searchCost (n^2) (lengthTime n k κ U))
def base (w j : ℕ) (τ : ℚ) (A : MatrixQ n) : Base := (n,header w n j τ,mcode w A)
theorem listT [NeZero n] (ho : port o q k κ U) (ha : WL.Sized k A) (ht : Bits k (τ:ℝ)) :
    let w := wd n k κ
    let j := 8*κ
    let d := (seek A τ q (order n) κ U (n^2) 1).1
    (searchList o).Runs (searchTime n k κ U) (base w j τ A) (endSeek w j (n^2+1) τ A d) := by
  intro w j d
  have v := seekT ho ha ht (n^2) (r:=1) le_rfl
  unfold searchList
  refine Box.Runs.seqT ?_ v
  unfold beginSearch
  apply Box.wiring _ _ _ (mcode w A) (countT (hasRoom n k κ) j τ false) <;> rfl
end GraphRegularity.Gate.Trial
