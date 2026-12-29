import TrialMasks
import TrialReverse
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def singletonList1  : Box (ℕ × Store × Store) (ℕ × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,a₀) => ((a₀,[]),(n₀,h₀)))
    (fun (a₀,d₀) (n₀,h₀) => (n₀,h₀,a₀,d₀))
def singletonList2  : Box (ℕ × Store × Store × Store) (ℕ × Store × Store × Store) :=
  (reverseBlocks).route (fun (n₀,h₀,a₀,d₀) => (d₀,(n₀,h₀,a₀)))
    (fun c₀ (n₀,h₀,a₀) => (n₀,h₀,a₀,c₀))
def singletonList3  : Box (ℕ × Store × Store × Store) (ℕ × Store × Store × Store × Store) :=
  (ones).route (fun (n₀,h₀,a₀,c₀) => ((n₀,h₀,[],[]),(a₀,c₀)))
    (fun (n₀,h₀,_,y₀) (a₀,c₀) => (n₀,h₀,a₀,y₀,c₀))
def singletonList4  : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store × Grid × Store) :=
  (maskAll).route (fun (n₀,h₀,a₀,y₀,c₀) => (n₀,(h₀,a₀,y₀,c₀)))
    (fun (n₀,i₀) (h₀,a₀,y₀,c₀) => (n₀,h₀,a₀,y₀,i₀,c₀))
def singletonList  :=
  singletonList1 ▷▷ singletonList2 ▷▷ singletonList3 ▷▷ singletonList4
def singletonListCost (n w : ℕ) :=
  let a := n*n*(w+1)
  Box.join (Copy.time a) (Box.join (blocksCost (n*n) w) (Box.join (onesCost n w) ((allCost n))))
theorem singletonT (n b j : ℕ) (τ : ℚ) (A : MatrixQ n) :
    let w := precision n b
    let h := header w n j τ
    let a := mcode w A
    let y := vcode w (entries A).weights
    let i := masks (entries A).t
    let c := coeffs w (entries A).t
    singletonList.Runs (singletonListCost n w) (n,h,a) (n,h,a,y,i,c) := by
  intro w h a y i c
  have a1 : singletonList1.Runs (Copy.time a.length) (n,h,a) (n,h,a,a) := by
    unfold singletonList1
    apply Box.wiring _ _ _ (n,h) (cloneT a) <;> rfl
  have a2 : singletonList2.Runs (blocksCost (n*n) w) (n,h,a,a) (n,h,a,c) := by
    unfold singletonList2
    apply Box.wiring _ _ _ (n,h,a) (reverseT w A) <;> rfl
  have a3 : singletonList3.Runs (onesCost n w) (n,h,a,c) (n,h,a,y,c) := by
    unfold singletonList3
    apply Box.wiring _ _ _ (a,c) (onesT n b j τ) <;> rfl
  have a4 : singletonList4.Runs (allCost n) (n,h,a,y,c) (n,h,a,y,i,c) := by
    unfold singletonList4
    apply Box.wiring _ _ _ (h,a,y,c) (maskAllT A) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4)))
  simpa only [a,lengthM] using! final
def fallback : Box Task Won :=
  singletonList.route (fun (r,m) => (m,r)) (fun v r => (r.pred,v))
theorem fallbackT (n b j : ℕ) (τ : ℚ) (A : MatrixQ n) :
    let w := precision n b
    fallback.Runs (singletonListCost n w) (task w j (n^2+1) τ A) (win w j τ A (entries A)) := by
  intro w
  rw [pow_two]
  unfold fallback
  apply Box.wiring _ _ _ (n*n+1) (singletonT n b j τ A) <;> rfl
end GraphRegularity.Gate.Trial
