import TrialBudget
import TrialAsk
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {n b j : ℕ} {M : MatrixQ n} {P : ℚ}
theorem glen (C : Cut (Fin n)) : (reply C).length = n+1+(n+1) := by
  simp [reply,Occ.Stack.Tr.packed,Occ.Stack.weakFields,Occ.Stack.tape,Occ.Stack.row];omega
def solve1  : Box (ℕ × Store × Store × Grid × Bool × Store) (ℕ × Store × Store × Bool × Store) :=
  (wipe (Option Bool)).route (fun (n₀,h₀,m₀,g₀,s₀,p₀) => (g₀,(n₀,h₀,m₀,s₀,p₀)))
    (fun () (n₀,h₀,m₀,s₀,p₀) => (n₀,h₀,m₀,s₀,p₀))
def solve2  : Box (ℕ × Store × Store × Bool × Store) (ℕ × Store × Store × Bool × Store) :=
  (exec rebuild).route (fun (n₀,h₀,m₀,s₀,p₀) => ((n₀,h₀,[],p₀),(m₀,s₀)))
    (fun (n₀,h₀,_,c₀) (m₀,s₀) => (n₀,h₀,m₀,s₀,c₀))
def solve3  : Box (ℕ × Store × Store × Bool × Store) (ℕ × Store × Store × Store × Store) :=
  (selectQ).route (fun (n₀,h₀,m₀,s₀,c₀) => ((n₀,c₀,m₀),(h₀,s₀)))
    (fun (n₀,m₀,c₀,y₀) (h₀,_) => (n₀,h₀,m₀,c₀,y₀))
def solve4  : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,m₀,c₀,y₀) => (m₀,(n₀,h₀,c₀,y₀)))
    (fun () (n₀,h₀,c₀,y₀) => (n₀,h₀,c₀,y₀))
def solve5  : Box (ℕ × Store × Store × Store) (ℕ × Store × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,c₀,y₀) => (c₀,(n₀,h₀,y₀)))
    (fun () (n₀,h₀,y₀) => (n₀,h₀,y₀))
def solve  :=
  solve1 ▷▷ solve2 ▷▷ solve3 ▷▷ solve4 ▷▷ solve5
def solveCost (n b j : ℕ) :=
  let w := width n b j
  let g := n+1+(n+1)
  let m := n*n*(w+1)
  let c := 5*(w+1)
  Box.join (g) (Box.join (rebuildTime n w) (Box.join (Choose.time n (budget n b j) j) (Box.join (m) ((c)))))
theorem solveT [NeZero n] (hn : n ≤ b) (hm : WL.Sized (budget n b j) M)
    (hp : Bits (budget n b j) (P:ℝ)) (C : Cut (Fin n)) (s : Bool) (τ : ℚ) :
    let w := width n b j
    let h := header w n j τ
    let m := mcode w M
    let g := reply C
    let p := record w P
    let y := vcode w (chooseQ (order n) M P j).1
    solve.Runs (solveCost n b j) (n,h,m,g,s,p) (n,h,y) := by
  intro w h m g p y
  let c := header w n j P
  have a1 : solve1.Runs (g.length) (n,h,m,g,s,p) (n,h,m,s,p) := by
    unfold solve1
    apply Box.wiring _ _ _ (n,h,m,s,p) (wipeT g) <;> rfl
  have a2 : solve2.Runs (rebuildTime n w) (n,h,m,s,p) (n,h,m,s,c) := by
    unfold solve2
    apply Box.wiring _ _ _ (m,s) (rebuildT (hn.trans (large n b j)) (largeJ n b j) τ P) <;> rfl
  have a3 : solve3.Runs (Choose.time n (budget n b j) j) (n,h,m,s,c) (n,h,m,c,y) := by
    unfold solve3
    apply Box.wiring _ _ _ (h,s) (selectT hm hp j) <;> rfl
  have a4 : solve4.Runs (m.length) (n,h,m,c,y) (n,h,c,y) := by
    unfold solve4
    apply Box.wiring _ _ _ (n,h,c,y) (wipeT m) <;> rfl
  have a5 : solve5.Runs (c.length) (n,h,c,y) (n,h,y) := by
    unfold solve5
    apply Box.wiring _ _ _ (n,h,y) (wipeT c) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4.seqT (a5))))
  simpa only [g,m,c,glen,lengthM,lenH] using! final
end GraphRegularity.Gate.Trial
