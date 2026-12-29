import TrialPrice
import TrialAbs
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n b U : ℕ} {M : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
def ask1 (o : Weak.Port α) : Box (ℕ × Store × Store) (ℕ × Store × Store × Grid) :=
  (call o).route (fun (n₀,h₀,m₀) => (m₀,(n₀,h₀)))
    (fun (m₀,g₀) (n₀,h₀) => (n₀,h₀,m₀,g₀))
def ask2  : Box (ℕ × Store × Store × Grid) (ℕ × Store × Store × Grid × Store) :=
  (copy Symbol).route (fun (n₀,h₀,m₀,g₀) => ((m₀,[]),(n₀,h₀,g₀)))
    (fun (m₀,d₀) (n₀,h₀,g₀) => (n₀,h₀,m₀,g₀,d₀))
def ask3  : Box (ℕ × Store × Store × Grid × Store) (ℕ × Store × Store × Grid × Store) :=
  (copy Symbol).route (fun (n₀,h₀,m₀,g₀,d₀) => ((h₀,d₀),(n₀,m₀,g₀)))
    (fun (h₀,e₀) (n₀,m₀,g₀) => (n₀,h₀,m₀,g₀,e₀))
def ask4  : Box (ℕ × Store × Store × Grid × Store) (ℕ × Store × Store × Grid × Store × Store) :=
  (exec (priceCode ⋉ .save)).route (fun (n₀,h₀,m₀,g₀,e₀) => ((n₀,e₀,g₀,[]),(h₀,m₀)))
    (fun (n₀,e₀,g₀,r₀) (h₀,m₀) => (n₀,h₀,m₀,g₀,e₀,r₀))
def ask5  : Box (ℕ × Store × Store × Grid × Store × Store) (ℕ × Store × Store × Grid × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,m₀,g₀,e₀,r₀) => (e₀,(n₀,h₀,m₀,g₀,r₀)))
    (fun () (n₀,h₀,m₀,g₀,r₀) => (n₀,h₀,m₀,g₀,r₀))
def ask6  : Box (ℕ × Store × Store × Grid × Store) (ℕ × Store × Store × Grid × Bool × Store) :=
  (absolute).route (fun (n₀,h₀,m₀,g₀,r₀) => (r₀,(n₀,h₀,m₀,g₀)))
    (fun (s₀,p₀) (n₀,h₀,m₀,g₀) => (n₀,h₀,m₀,g₀,s₀,p₀))
def ask (o : Weak.Port α) :=
  (ask1 o) ▷▷ ask2 ▷▷ ask3 ▷▷ ask4 ▷▷ ask5 ▷▷ ask6
def askCost (n w U : ℕ) :=
  let m := n*n*(w+1)
  let h := 5*(w+1)
  let e := h+m
  Box.join (U) (Box.join (Copy.time m) (Box.join (Copy.time h) (Box.join (rate n w) (Box.join (e) ((w+1+(w+1)))))))
theorem askT (ho : Weak.Contract o q (precision n b) b U) (hm : WL.Sized b M)
    (j : ℕ) (τ : ℚ) :
    let w := precision n b
    let h := header w n j τ
    let m := mcode w M
    let g := reply (q M)
    let v := read M (q M)
    let s := decide (v<0)
    let p := record w |v|
    (ask o).Runs (askCost n w U) (n,h,m) (n,h,m,g,s,p) := by
  intro w h m g v s p
  let e := h++m
  let r := record w v
  have a1 : (ask1 o).Runs (U) (n,h,m) (n,h,m,g) := by
    unfold ask1
    apply Box.wiring _ _ _ (n,h) (callT ho hm) <;> rfl
  have a2 : ask2.Runs (Copy.time m.length) (n,h,m,g) (n,h,m,g,m) := by
    unfold ask2
    apply Box.wiring _ _ _ (n,h,g) (cloneT m) <;> rfl
  have a3 : ask3.Runs (Copy.time h.length) (n,h,m,g,m) (n,h,m,g,e) := by
    unfold ask3
    apply Box.wiring _ _ _ (n,m,g) (copyT h m) <;> rfl
  have a4 : ask4.Runs (rate n w) (n,h,m,g,e) (n,h,m,g,e,r) := by
    unfold ask4
    apply Box.wiring _ _ _ (h,m) (score hm (q M) j τ) <;> rfl
  have a5 : ask5.Runs (e.length) (n,h,m,g,e,r) (n,h,m,g,r) := by
    unfold ask5
    apply Box.wiring _ _ _ (n,h,m,g,r) (wipeT e) <;> rfl
  have a6 : ask6.Runs (w+1+(w+1)) (n,h,m,g,r) (n,h,m,g,s,p) := by
    unfold ask6
    apply Box.wiring _ _ _ (n,h,m,g) (absT w v) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4.seqT (a5.seqT (a6)))))
  simpa only [e,h,m,List.length_append,lengthM,lenH] using! final
end GraphRegularity.Gate.Trial
