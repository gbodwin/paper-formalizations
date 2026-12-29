import TrialJudge
import TrialAsk
import TrialPrepare
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n b j U : ℕ} {A F : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {z : DistQ n} {τ : ℚ}
def inspectR1  : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store) :=
  (prepare false).route (fun (n₀,h₀,z₀,a₀,f₀) => ((n₀,h₀,z₀,a₀,f₀),()))
    (fun (n₀,h₀,z₀,a₀,f₀,m₀) () => (n₀,h₀,z₀,a₀,f₀,m₀))
def inspectR2 (o : Weak.Port α) : Box (ℕ × Store × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store × Grid × Bool × Store) :=
  (ask o).route (fun (n₀,h₀,z₀,a₀,f₀,m₀) => ((n₀,h₀,m₀),(z₀,a₀,f₀)))
    (fun (n₀,h₀,m₀,g₀,s₀,p₀) (z₀,a₀,f₀) => (n₀,h₀,z₀,a₀,f₀,m₀,g₀,s₀,p₀))
def inspectR3  : Box (ℕ × Store × Store × Store × Store × Store × Grid × Bool × Store) (ℕ × Store × Store × Store × Store × Grid × Bool × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,z₀,a₀,f₀,m₀,g₀,s₀,p₀) => (m₀,(n₀,h₀,z₀,a₀,f₀,g₀,s₀,p₀)))
    (fun () (n₀,h₀,z₀,a₀,f₀,g₀,s₀,p₀) => (n₀,h₀,z₀,a₀,f₀,g₀,s₀,p₀))
def inspectR4  : Box (ℕ × Store × Store × Store × Store × Grid × Bool × Store) (ℕ × Store × Store × Store × Store × Grid × Bool × Store) :=
  (judge).route (fun (n₀,h₀,z₀,a₀,f₀,g₀,s₀,p₀) => ((n₀,h₀,s₀,p₀),(z₀,a₀,f₀,g₀)))
    (fun (n₀,h₀,b₀,c₀) (z₀,a₀,f₀,g₀) => (n₀,h₀,z₀,a₀,f₀,g₀,b₀,c₀))
def inspectR (o : Weak.Port α) :=
  inspectR1 ▷▷ (inspectR2 o) ▷▷ inspectR3 ▷▷ inspectR4
def inspectRCost (n w U : ℕ) :=
  let m := n*n*(w+1)
  Box.join (prepareCost n w false) (Box.join (askCost n w U) (Box.join (m) ((judgeCost n w))))
theorem inspectRT [NeZero n] (ho : Weak.Contract o q (width n b j) (level n b j) U)
    (hn : n ≤ b) (ha : WL.Sized b A) (ht : Bits b (τ:ℝ))
    (hz : WL.Sized b z) (hf : WL.Sized b F) :
    let w := width n b j
    let h := header w n j τ
    let zc := vcode w z
    let a := mcode w A
    let f := mcode w F
    let M := resid A z F
    let g := reply (q M)
    let v := read M (q M)
    let ok := decide (|v| ≤ 2*τ)
    let c := record w (factorQ τ v)
    (inspectR o).Runs (inspectRCost n w U) (n,h,zc,a,f) (n,h,zc,a,f,g,ok,c) := by
  intro w h zc a f M g v ok c
  let m := mcode w M
  let p := record w |v|
  let s := decide (v<0)
  have l := large n b j
  have a1 : inspectR1.Runs (prepareCost n w false) (n,h,zc,a,f) (n,h,zc,a,f,m) := by
    unfold inspectR1
    apply Box.wiring _ _ _ () (prepareT (hn.trans l) (ha.mono l) (hz.mono l) (hf.mono l) j τ false) <;> rfl
  have a2 : (inspectR2 o).Runs (askCost n w U) (n,h,zc,a,f,m) (n,h,zc,a,f,m,g,s,p) := by
    unfold inspectR2
    apply Box.wiring _ _ _ (zc,a,f) (askT ho (smallR hn ha hz hf j) j τ) <;> rfl
  have a3 : inspectR3.Runs (m.length) (n,h,zc,a,f,m,g,s,p) (n,h,zc,a,f,g,s,p) := by
    unfold inspectR3
    apply Box.wiring _ _ _ (n,h,zc,a,f,g,s,p) (wipeT m) <;> rfl
  have a4 : inspectR4.Runs (judgeCost n w) (n,h,zc,a,f,g,s,p) (n,h,zc,a,f,g,ok,c) := by
    unfold inspectR4
    apply Box.wiring _ _ _ (zc,a,f,g) (judgeT (v:=v) (ht.mono l) (smallV hn ha hz hf (q M) j) n j) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4)))
  simpa only [m,lengthM] using! final
end GraphRegularity.Gate.Trial
