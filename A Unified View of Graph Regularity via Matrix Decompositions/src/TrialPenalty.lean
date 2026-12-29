import TrialSolve
import TrialAdvance
import TrialPrepare
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n b κ k U : ℕ} {A F : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n}
def next (A : MatrixQ n) (q : OracleQ n) (κ : ℕ) (x : DistQ n) (F : MatrixQ n) :=
  stepQ x (playQ x) (failed A q (order n) κ (playQ x) F).1
theorem prob [NeZero n] (hx : WL.Scores k x) : Learn.Prob (pack (playQ x)) := by
  rw [play_eq]
  apply Learn.play_prob
  intro i
  exact Rat.cast_nonneg.mpr (Pass.positive hx i)
theorem nextScores [NeZero n] (hx : WL.Scores k x) (A : MatrixQ n) (q : OracleQ n)
    (κ : ℕ) (F : MatrixQ n) : WL.Scores (k+n) (next A q κ x F) :=
  WL.step_scores hx (WL.fail_scores q κ (prob hx))
def penalty1  : Box (ℕ × Store × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store × Store) :=
  (prepare true).route (fun (n₀,h₀,a₀,x₀,z₀,f₀) => ((n₀,h₀,z₀,a₀,f₀),x₀))
    (fun (n₀,h₀,z₀,a₀,f₀,m₀) x₀ => (n₀,h₀,a₀,x₀,z₀,f₀,m₀))
def penalty2  : Box (ℕ × Store × Store × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,a₀,x₀,z₀,f₀,m₀) => (f₀,(n₀,h₀,a₀,x₀,z₀,m₀)))
    (fun () (n₀,h₀,a₀,x₀,z₀,m₀) => (n₀,h₀,a₀,x₀,z₀,m₀))
def penalty3 (o : Weak.Port α) : Box (ℕ × Store × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store × Grid × Bool × Store) :=
  (ask o).route (fun (n₀,h₀,a₀,x₀,z₀,m₀) => ((n₀,h₀,m₀),(a₀,x₀,z₀)))
    (fun (n₀,h₀,m₀,g₀,s₀,p₀) (a₀,x₀,z₀) => (n₀,h₀,a₀,x₀,z₀,m₀,g₀,s₀,p₀))
def penalty4  : Box (ℕ × Store × Store × Store × Store × Store × Grid × Bool × Store) (ℕ × Store × Store × Store × Store × Store) :=
  (solve).route (fun (n₀,h₀,a₀,x₀,z₀,m₀,g₀,s₀,p₀) => ((n₀,h₀,m₀,g₀,s₀,p₀),(a₀,x₀,z₀)))
    (fun (n₀,h₀,y₀) (a₀,x₀,z₀) => (n₀,h₀,a₀,x₀,z₀,y₀))
def penalty5  : Box (ℕ × Store × Store × Store × Store × Store) (ℕ × Store × Store × Store) :=
  (advance).route (fun (n₀,h₀,a₀,x₀,z₀,y₀) => ((n₀,h₀,x₀,z₀,y₀),a₀))
    (fun (n₀,h₀,v₀) a₀ => (n₀,h₀,a₀,v₀))
def penalty (o : Weak.Port α) :=
  penalty1 ▷▷ penalty2 ▷▷ (penalty3 o) ▷▷ penalty4 ▷▷ penalty5
def penaltyCost (n b j U : ℕ) :=
  let w := width n b j
  let f := n*n*(w+1)
  Box.join (prepareCost n w true) (Box.join (f) (Box.join (askCost n w U) (Box.join (solveCost n b j) ((advanceCost n w)))))
theorem penaltyT [NeZero n] (ho : Weak.Contract o q (width n b (8*κ)) (level n b (8*κ)) U)
    (hn : n ≤ b) (ha : WL.Sized b A) (hx : WL.Scores k x) (hk : k ≤ b)
    (hz : WL.Sized b (playQ x)) (hf : WL.Sized b F) (τ : ℚ) :
    let j := 8*κ
    let w := width n b j
    let h := header w n j τ
    let a := mcode w A
    let xc := vcode w x
    let zc := vcode w (playQ x)
    let f := mcode w F
    let v := vcode w (next A q κ x F)
    (penalty o).Runs (penaltyCost n b j U) (n,h,a,xc,zc,f) (n,h,a,v) := by
  intro j w h a xc zc f v
  let M := hadQ A F
  let m := mcode w M
  let g := reply (q M)
  let r := read M (q M)
  let s := decide (r<0)
  let p := record w |r|
  let Y := (chooseQ (order n) M |r| j).1
  let y := vcode w Y
  have l := large n b j
  have hm := smallM ha hf j
  have hp := smallP ha hf (q M) j
  have hy : WL.Sized (level n b j) Y :=
    (choose_sized _ _ _ _).mono (largeY n b j)
  have eq : (failed A q (order n) κ (playQ x) F).1 = loss (weightsQ (playQ x)) Y := by
    simp only [failed,store_eq,view_eq];rfl
  have hs := WL.fail_scores (A:=A) (F:=F) q κ (prob hx)
  rw [eq] at hs
  have ev : v = vcode w (stepQ x (playQ x) (loss (weightsQ (playQ x)) Y)) := by
    unfold v next;rw [eq]
  have a1 : penalty1.Runs (prepareCost n w true) (n,h,a,xc,zc,f) (n,h,a,xc,zc,f,m) := by
    unfold penalty1
    apply Box.wiring _ _ _ xc (prepareT (hn.trans l) (ha.mono l) (hz.mono l) (hf.mono l) j τ true) <;> rfl
  have a2 : penalty2.Runs (f.length) (n,h,a,xc,zc,f,m) (n,h,a,xc,zc,m) := by
    unfold penalty2
    apply Box.wiring _ _ _ (n,h,a,xc,zc,m) (wipeT f) <;> rfl
  have a3 : (penalty3 o).Runs (askCost n w U) (n,h,a,xc,zc,m) (n,h,a,xc,zc,m,g,s,p) := by
    unfold penalty3
    apply Box.wiring _ _ _ (a,xc,zc) (askT ho (hm.mono (reserve n b j)) j τ) <;> rfl
  have a4 : penalty4.Runs (solveCost n b j) (n,h,a,xc,zc,m,g,s,p) (n,h,a,xc,zc,y) := by
    unfold penalty4
    apply Box.wiring _ _ _ (a,xc,zc) (solveT hn hm hp (q M) s τ) <;> rfl
  have a5 : penalty5.Runs (advanceCost n w) (n,h,a,xc,zc,y) (n,h,a,v) := by
    unfold penalty5
    rw [ev]
    apply Box.wiring _ _ _ a (advanceT (hn.trans l) hx (hk.trans l) (hz.mono l) (Pass.played hx) hy hs j τ) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4.seqT (a5))))
  simpa only [f,lengthM] using! final
end GraphRegularity.Gate.Trial
