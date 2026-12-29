import TrialProduce
import TrialHistory
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
abbrev Live := ℕ × ℕ × Store × Store × Store
abbrev Pending := ℕ × ℕ × Store × Store × Store × Store × Store × Grid × Store
abbrev Won := ℕ × ℕ × Store × Store × Store × Grid × Store
variable {n b r : ℕ} {z : DistQ n}
def win (w j : ℕ) (τ : ℚ) (A : MatrixQ n) (R : Machine.Record n) : Won :=
  (R.len,n,header w n j τ,mcode w A,vcode w R.weights,masks R.t,coeffs w R.t)
def pending (w j : ℕ) (τ : ℚ) (A : MatrixQ n) (x z : DistQ n) (D : Prefix n r) : Pending :=
  (r,n,header w n j τ,mcode w A,vcode w x,vcode w z,mcode w D.F,masks D,coeffs w D)
def live (w j r : ℕ) (τ : ℚ) (A : MatrixQ n) (x : DistQ n) : Live :=
  (r,n,header w n j τ,mcode w A,vcode w x)
def succeed1  : Box (ℕ × ℕ × Store × Store × Store × Store × Store × Grid × Store) (ℕ × ℕ × Store × Store × Store × Store × Grid × Store) :=
  (wipe Symbol).route (fun (l₀,n₀,h₀,a₀,x₀,z₀,f₀,i₀,d₀) => (x₀,(l₀,n₀,h₀,a₀,z₀,f₀,i₀,d₀)))
    (fun () (l₀,n₀,h₀,a₀,z₀,f₀,i₀,d₀) => (l₀,n₀,h₀,a₀,z₀,f₀,i₀,d₀))
def succeed2  : Box (ℕ × ℕ × Store × Store × Store × Store × Grid × Store) (ℕ × ℕ × Store × Store × Store × Grid × Store) :=
  (wipe Symbol).route (fun (l₀,n₀,h₀,a₀,z₀,f₀,i₀,d₀) => (f₀,(l₀,n₀,h₀,a₀,z₀,i₀,d₀)))
    (fun () (l₀,n₀,h₀,a₀,z₀,i₀,d₀) => (l₀,n₀,h₀,a₀,z₀,i₀,d₀))
def succeed3  : Box (ℕ × ℕ × Store × Store × Store × Grid × Store) (ℕ × ℕ × Store × Store × Store × Grid × Store) :=
  (produce).route (fun (l₀,n₀,h₀,a₀,z₀,i₀,d₀) => ((n₀,h₀,z₀),(l₀,a₀,i₀,d₀)))
    (fun (n₀,h₀,y₀) (l₀,a₀,i₀,d₀) => (l₀,n₀,h₀,a₀,y₀,i₀,d₀))
def succeed  :=
  succeed1 ▷▷ succeed2 ▷▷ succeed3
def succeedCost (n w : ℕ) :=
  let xc := n*(w+1)
  let f := n*n*(w+1)
  Box.join (xc) (Box.join (f) ((produceCost n w)))
theorem succeedT (hn : n ≤ b) (hz : WL.Sized b z) (j : ℕ) (τ : ℚ)
    (A : MatrixQ n) (x : DistQ n) (D : Prefix n r) :
    let w := precision n b
    succeed.Runs (succeedCost n w) (pending w j τ A x z D) (win w j τ A ⟨r,weightsQ z,D⟩) := by
  intro w
  let h := header w n j τ
  let a := mcode w A
  let xc := vcode w x
  let zc := vcode w z
  let f := mcode w D.F
  let i := masks D
  let d := coeffs w D
  let y := vcode w (weightsQ z)
  have a1 : succeed1.Runs (xc.length) (r,n,h,a,xc,zc,f,i,d) (r,n,h,a,zc,f,i,d) := by
    unfold succeed1
    apply Box.wiring _ _ _ (r,n,h,a,zc,f,i,d) (wipeT xc) <;> rfl
  have a2 : succeed2.Runs (f.length) (r,n,h,a,zc,f,i,d) (r,n,h,a,zc,i,d) := by
    unfold succeed2
    apply Box.wiring _ _ _ (r,n,h,a,zc,i,d) (wipeT f) <;> rfl
  have a3 : succeed3.Runs (produceCost n w) (r,n,h,a,zc,i,d) (r,n,h,a,y,i,d) := by
    unfold succeed3
    apply Box.wiring _ _ _ (r,a,i,d) (produceT hn hz j τ) <;> rfl
  have final := a1.seqT (a2.seqT (a3))
  simpa only [xc,f,lenX,lengthM] using! final
end GraphRegularity.Gate.Trial
