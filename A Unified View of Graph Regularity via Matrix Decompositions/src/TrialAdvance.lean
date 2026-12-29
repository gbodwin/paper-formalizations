import TrialLoss
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {n b k : ℕ} {x z Y : DistQ n}
def advance1  : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,x₀,z₀,y₀) => ((z₀,y₀),(n₀,h₀,x₀)))
    (fun (z₀,d₀) (n₀,h₀,x₀) => (n₀,h₀,x₀,z₀,d₀))
def advance2  : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,x₀,z₀,d₀) => ((h₀,d₀),(n₀,x₀,z₀)))
    (fun (h₀,e₀) (n₀,x₀,z₀) => (n₀,h₀,x₀,z₀,e₀))
def advance3  : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store) :=
  (computeVec divide).route (fun (n₀,h₀,x₀,z₀,e₀) => ((n₀,e₀),(h₀,x₀,z₀)))
    (fun (n₀,a₀) (h₀,x₀,z₀) => (n₀,h₀,x₀,z₀,a₀))
def advance4  : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store) :=
  (move Symbol).route (fun (n₀,h₀,x₀,z₀,a₀) => ((z₀,a₀),(n₀,h₀,x₀)))
    (fun t₀ (n₀,h₀,x₀) => (n₀,h₀,x₀,t₀))
def advance5  : Box (ℕ × Store × Store × Store) (ℕ × Store × Store) :=
  (move Symbol).route (fun (n₀,h₀,x₀,t₀) => ((x₀,t₀),(n₀,h₀)))
    (fun r₀ (n₀,h₀) => (n₀,h₀,r₀))
def advance6  : Box (ℕ × Store × Store) (ℕ × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,r₀) => ((h₀,r₀),n₀))
    (fun (h₀,v₀) n₀ => (n₀,h₀,v₀))
def advance7  : Box (ℕ × Store × Store) (ℕ × Store × Store) :=
  (computeVec LearnRun.update).route (fun (n₀,h₀,v₀) => ((n₀,v₀),h₀))
    (fun (n₀,u₀) h₀ => (n₀,h₀,u₀))
def advance  :=
  advance1 ▷▷ advance2 ▷▷ advance3 ▷▷ advance4 ▷▷ advance5 ▷▷ advance6 ▷▷ advance7
def advanceCost (n w : ℕ) :=
  let zc := n*(w+1)
  let xc := zc
  let h := 5*(w+1)
  Box.join (Copy.time zc) (Box.join (Copy.time h) (Box.join (lossCost n w) (Box.join (Copy.time zc) (Box.join (Copy.time xc) (Box.join (Copy.time h) ((Calc.stepCost n w)))))))
theorem advanceT (hn : n ≤ b) (hx : WL.Scores k x) (hk : k ≤ b)
    (hz : WL.Sized b z) (hp : ∀ i, 0 ≤ z i) (hy : WL.Sized b Y)
    (ha : WL.Scores n (loss (weightsQ z) Y)) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    let h := header w n j τ
    let xc := vcode w x
    let zc := vcode w z
    let y := vcode w Y
    let u := vcode w (stepQ x z (loss (weightsQ z) Y))
    advance.Runs (advanceCost n w) (n,h,xc,zc,y) (n,h,u) := by
  intro w h xc zc y u
  let d := zc++y
  let e := h++d
  let a := vcode w (loss (weightsQ z) Y)
  let t := zc++a
  let r := xc++t
  let v := h++r
  have a1 : advance1.Runs (Copy.time zc.length) (n,h,xc,zc,y) (n,h,xc,zc,d) := by
    unfold advance1
    apply Box.wiring _ _ _ (n,h,xc) (copyT zc y) <;> rfl
  have a2 : advance2.Runs (Copy.time h.length) (n,h,xc,zc,d) (n,h,xc,zc,e) := by
    unfold advance2
    apply Box.wiring _ _ _ (n,xc,zc) (copyT h d) <;> rfl
  have a3 : advance3.Runs (lossCost n w) (n,h,xc,zc,e) (n,h,xc,zc,a) := by
    unfold advance3
    apply Box.wiring _ _ _ (h,xc,zc) (lossT hn hz hy j τ) <;> rfl
  have a4 : advance4.Runs (Copy.time zc.length) (n,h,xc,zc,a) (n,h,xc,t) := by
    unfold advance4
    apply Box.wiring _ _ _ (n,h,xc) (moveT zc a) <;> rfl
  have a5 : advance5.Runs (Copy.time xc.length) (n,h,xc,t) (n,h,r) := by
    unfold advance5
    apply Box.wiring _ _ _ (n,h) (moveT xc t) <;> rfl
  have a6 : advance6.Runs (Copy.time h.length) (n,h,r) (n,h,v) := by
    unfold advance6
    apply Box.wiring _ _ _ n (copyT h r) <;> rfl
  have a7 : advance7.Runs (Calc.stepCost n w) (n,h,v) (n,h,u) := by
    unfold advance7
    apply Box.wiring _ _ _ h (updateT hx hk hz hp ha hn j τ) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4.seqT (a5.seqT (a6.seqT (a7))))))
  simpa only [h,zc,xc,lenH,lenX] using! final
end GraphRegularity.Gate.Trial
