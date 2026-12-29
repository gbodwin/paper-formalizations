import TrialInstall
import TrialInspect
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n b j U : ℕ} {A F : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {z : DistQ n} {τ : ℚ}
def testR1 (o : Weak.Port α) : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Grid × Bool × Store) :=
  (inspectR o).route (fun (n₀,h₀,z₀,a₀,f₀) => ((n₀,h₀,z₀,a₀,f₀),()))
    (fun (n₀,h₀,z₀,a₀,f₀,g₀,b₀,c₀) () => (n₀,h₀,z₀,a₀,f₀,g₀,b₀,c₀))
def testR2  : Box (ℕ × Store × Store × Store × Store × Grid × Bool × Store) (ℕ × Store × Store × Store × Store × Bool × Store) :=
  (wipe (Option Bool)).route (fun (n₀,h₀,z₀,a₀,f₀,g₀,b₀,c₀) => (g₀,(n₀,h₀,z₀,a₀,f₀,b₀,c₀)))
    (fun () (n₀,h₀,z₀,a₀,f₀,b₀,c₀) => (n₀,h₀,z₀,a₀,f₀,b₀,c₀))
def testR3  : Box (ℕ × Store × Store × Store × Store × Bool × Store) (ℕ × Store × Store × Store × Store × Bool) :=
  (wipe Symbol).route (fun (n₀,h₀,z₀,a₀,f₀,b₀,c₀) => (c₀,(n₀,h₀,z₀,a₀,f₀,b₀)))
    (fun () (n₀,h₀,z₀,a₀,f₀,b₀) => (n₀,h₀,z₀,a₀,f₀,b₀))
def testR (o : Weak.Port α) :=
  (testR1 o) ▷▷ testR2 ▷▷ testR3
def testRCost (n w U : ℕ) :=
  let g := n+1+(n+1)
  let c := w+1
  Box.join (inspectRCost n w U) (Box.join (g) ((c)))
theorem testRT [NeZero n] (ho : Weak.Contract o q (width n b j) (level n b j) U)
    (hn : n ≤ b) (ha : WL.Sized b A) (ht : Bits b (τ:ℝ))
    (hz : WL.Sized b z) (hf : WL.Sized b F) :
    let w := width n b j
    let h := header w n j τ
    let zc := vcode w z
    let a := mcode w A
    let f := mcode w F
    (testR o).Runs (testRCost n w U) (n,h,zc,a,f) (n,h,zc,a,f,accepted A τ q z F) := by
  intro w h zc a f
  let M := resid A z F
  let g := reply (q M)
  let v := read M (q M)
  let c := record w (factorQ τ v)
  let ok := decide (|v| ≤ 2*τ)
  simp only [accepted,residView]
  have a1 : (testR1 o).Runs (inspectRCost n w U) (n,h,zc,a,f) (n,h,zc,a,f,g,ok,c) := by
    unfold testR1
    apply Box.wiring _ _ _ () (inspectRT ho hn ha ht hz hf) <;> rfl
  have a2 : testR2.Runs (g.length) (n,h,zc,a,f,g,ok,c) (n,h,zc,a,f,ok,c) := by
    unfold testR2
    apply Box.wiring _ _ _ (n,h,zc,a,f,ok,c) (wipeT g) <;> rfl
  have a3 : testR3.Runs (c.length) (n,h,zc,a,f,ok,c) (n,h,zc,a,f,ok) := by
    unfold testR3
    apply Box.wiring _ _ _ (n,h,zc,a,f,ok) (wipeT c) <;> rfl
  have final := a1.seqT (a2.seqT (a3))
  simpa only [c,g,glen,record,digits_length,List.length_append,List.length_cons,List.length_nil] using! final
end GraphRegularity.Gate.Trial
