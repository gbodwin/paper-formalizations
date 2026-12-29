import TrialPenalty
import TrialSucceed
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n b κ r U k : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {D : Prefix n r}
def retryR1  : Box (ℕ × ℕ × Store × Store × Store × Store × Store × Grid × Store) (ℕ × ℕ × Store × Store × Store × Store × Store × Store) :=
  (wipe (Option Bool)).route (fun (l₀,n₀,h₀,a₀,x₀,z₀,f₀,i₀,d₀) => (i₀,(l₀,n₀,h₀,a₀,x₀,z₀,f₀,d₀)))
    (fun () (l₀,n₀,h₀,a₀,x₀,z₀,f₀,d₀) => (l₀,n₀,h₀,a₀,x₀,z₀,f₀,d₀))
def retryR2  : Box (ℕ × ℕ × Store × Store × Store × Store × Store × Store) (ℕ × ℕ × Store × Store × Store × Store × Store) :=
  (wipe Symbol).route (fun (l₀,n₀,h₀,a₀,x₀,z₀,f₀,d₀) => (d₀,(l₀,n₀,h₀,a₀,x₀,z₀,f₀)))
    (fun () (l₀,n₀,h₀,a₀,x₀,z₀,f₀) => (l₀,n₀,h₀,a₀,x₀,z₀,f₀))
def retryR3 (o : Weak.Port α) : Box (ℕ × ℕ × Store × Store × Store × Store × Store) (ℕ × ℕ × Store × Store × Store) :=
  (penalty o).route (fun (l₀,n₀,h₀,a₀,x₀,z₀,f₀) => ((n₀,h₀,a₀,x₀,z₀,f₀),l₀))
    (fun (n₀,h₀,a₀,v₀) l₀ => (l₀,n₀,h₀,a₀,v₀))
def retryR (o : Weak.Port α) :=
  retryR1 ▷▷ retryR2 ▷▷ (retryR3 o)
def retryRCost (n b j r U : ℕ) :=
  let w := width n b j
  let i := r*(n+1+(n+1))
  let d := r*(w+1)
  Box.join (i) (Box.join (d) ((penaltyCost n b j U)))
theorem retryRT [NeZero n] (ho : Weak.Contract o q (width n b (8*κ)) (level n b (8*κ)) U)
    (hn : n ≤ b) (ha : WL.Sized b A) (hx : WL.Scores k x) (hk : k ≤ b)
    (hz : WL.Sized b (playQ x)) (hf : WL.Sized b D.F) (τ : ℚ) :
    let j := 8*κ
    let w := width n b j
    (retryR o).Runs (retryRCost n b j r U) (pending w j τ A x (playQ x) D)
      (live w j r τ A (next A q κ x D.F)) := by
  intro j w
  let h := header w n j τ
  let a := mcode w A
  let xc := vcode w x
  let zc := vcode w (playQ x)
  let f := mcode w D.F
  let i := masks D
  let d := coeffs w D
  let v := vcode w (next A q κ x D.F)
  have a1 : retryR1.Runs (i.length) (r,n,h,a,xc,zc,f,i,d) (r,n,h,a,xc,zc,f,d) := by
    unfold retryR1
    apply Box.wiring _ _ _ (r,n,h,a,xc,zc,f,d) (wipeT i) <;> rfl
  have a2 : retryR2.Runs (d.length) (r,n,h,a,xc,zc,f,d) (r,n,h,a,xc,zc,f) := by
    unfold retryR2
    apply Box.wiring _ _ _ (r,n,h,a,xc,zc,f) (wipeT d) <;> rfl
  have a3 : (retryR3 o).Runs (penaltyCost n b j U) (r,n,h,a,xc,zc,f) (r,n,h,a,v) := by
    unfold retryR3
    apply Box.wiring _ _ _ r (penaltyT ho hn ha hx hk hz hf τ) <;> rfl
  have final := a1.seqT (a2.seqT (a3))
  simpa only [i,d,masksLen,coeffsLen] using! final
end GraphRegularity.Gate.Trial
