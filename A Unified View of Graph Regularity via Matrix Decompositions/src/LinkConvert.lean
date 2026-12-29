import LinkWeights
import LinkHeader
import LinkFields
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
def convert1  : Box (ℕ × ℕ × Store × Store × Store × Grid × Store) (ℕ × ℕ × Store × Store × Store × Grid) :=
  (wipe Symbol).route (fun (l₀,n₀,h₀,a₀,y₀,i₀,c₀) => (c₀,(l₀,n₀,h₀,a₀,y₀,i₀)))
    (fun () (l₀,n₀,h₀,a₀,y₀,i₀) => (l₀,n₀,h₀,a₀,y₀,i₀))
def convert2  : Box (ℕ × ℕ × Store × Store × Store × Grid) (ℕ × ℕ × Store × Store × Store × Grid) :=
  (unpack).route (fun (l₀,n₀,h₀,a₀,y₀,i₀) => (i₀,(l₀,n₀,h₀,a₀,y₀)))
    (fun g₀ (l₀,n₀,h₀,a₀,y₀) => (l₀,n₀,h₀,a₀,y₀,g₀))
def convert3  : Box (ℕ × ℕ × Store × Store × Store × Grid) (ℕ × ℕ × Store × Store × Grid × Tape) :=
  (graph).route (fun (l₀,n₀,h₀,a₀,y₀,g₀) => (a₀,(l₀,n₀,h₀,y₀,g₀)))
    (fun t₀ (l₀,n₀,h₀,y₀,g₀) => (l₀,n₀,h₀,y₀,g₀,t₀))
def convert4  : Box (ℕ × ℕ × Store × Store × Grid × Tape) (ℕ × ℕ × ℕ × Store × Grid × Tape) :=
  (measure).route (fun (l₀,n₀,h₀,y₀,g₀,t₀) => (h₀,(l₀,n₀,y₀,g₀,t₀)))
    (fun w₀ (l₀,n₀,y₀,g₀,t₀) => (l₀,n₀,w₀,y₀,g₀,t₀))
def convert5  : Box (ℕ × ℕ × ℕ × Store × Grid × Tape) (ℕ × ℕ × ℕ × ℕ × Store × Grid × Tape) :=
  (calibrator).route (fun (l₀,n₀,w₀,y₀,g₀,t₀) => ((n₀,l₀),(w₀,y₀,g₀,t₀)))
    (fun (n₀,l₀,d₀) (w₀,y₀,g₀,t₀) => (n₀,l₀,w₀,d₀,y₀,g₀,t₀))
def convert6  : Box (ℕ × ℕ × ℕ × ℕ × Store × Grid × Tape) (ℕ × ℕ × ℕ × Store × Grid × Tape) :=
  (widen).route (fun (n₀,l₀,w₀,d₀,y₀,g₀,t₀) => ((n₀,w₀,d₀,y₀),(l₀,g₀,t₀)))
    (fun (n₀,z₀,m₀) (l₀,g₀,t₀) => (n₀,l₀,z₀,m₀,g₀,t₀))
def convert  :=
  convert1 ▷▷ convert2 ▷▷ convert3 ▷▷ convert4 ▷▷ convert5 ▷▷ convert6
def convertCost (n w l : ℕ) :=
  let c := l*(w+1)
  let d := divisions n l
  Box.join (c) (Box.join (orderCost n l) (Box.join (graphCost n w) (Box.join (headCost w) (Box.join (gridTime n l) ((widenCost n w d))))))
theorem convertT [NeZero n] (hw : 0 < w) (g : Fin n → Fin n → Bool)
    (R : Machine.Record n) (hv : Legal n w R.weights) (j : ℕ) (τ : ℚ) :
    let l := R.len
    let d := divisions n l
    let z := target n w d
    let m := Balanced.Buffer.buf z d R.weights
    convert.Runs (convertCost n w l) (win w j τ (graphQ g) R)
      (n,l,z,m,Key.fields R.t.mask,Key.Finish.graph g) := by
  intro l d z m
  let c := coeffs w R.t
  let h := LearnRun.header w n j τ
  let i := masks R.t
  let a := mcode w (graphQ g)
  let y := vcode w R.weights
  let t := Key.Finish.graph g
  have a1 : convert1.Runs (c.length) (l,n,h,a,y,i,c) (l,n,h,a,y,i) := by
    unfold convert1
    apply Box.wiring _ _ _ (l,n,h,a,y,i) (wipeT c) <;> rfl
  have a2 : convert2.Runs (orderCost n l) (l,n,h,a,y,i) (l,n,h,a,y,(Key.fields R.t.mask)) := by
    unfold convert2
    apply Box.wiring _ _ _ (l,n,h,a,y) (unpackT R.t.mask) <;> rfl
  have a3 : convert3.Runs (graphCost n w) (l,n,h,a,y,(Key.fields R.t.mask)) (l,n,h,y,(Key.fields R.t.mask),t) := by
    unfold convert3
    apply Box.wiring _ _ _ (l,n,h,y,(Key.fields R.t.mask)) (graphT hw g) <;> rfl
  have a4 : convert4.Runs (headCost w) (l,n,h,y,(Key.fields R.t.mask),t) (l,n,w,y,(Key.fields R.t.mask),t) := by
    unfold convert4
    apply Box.wiring _ _ _ (l,n,y,(Key.fields R.t.mask),t) (measureT w n j τ) <;> rfl
  have a5 : convert5.Runs (gridTime n l) (l,n,w,y,(Key.fields R.t.mask),t) (n,l,w,d,y,(Key.fields R.t.mask),t) := by
    unfold convert5
    apply Box.wiring _ _ _ (w,y,(Key.fields R.t.mask),t) (calibratorT n l) <;> rfl
  have a6 : convert6.Runs (widenCost n w d) (n,l,w,d,y,(Key.fields R.t.mask),t) (n,l,z,m,(Key.fields R.t.mask),t) := by
    unfold convert6
    apply Box.wiring _ _ _ (l,(Key.fields R.t.mask),t) (widenT hv d) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4.seqT (a5.seqT (a6)))))
  rw [show c.length=l*(w+1) from coeffsLen _ _] at final
  exact final
end GraphRegularity.Gate.Trial.Handoff
