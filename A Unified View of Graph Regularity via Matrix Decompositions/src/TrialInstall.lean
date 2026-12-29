import TrialAdd
import TrialSolve
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {n b : ℕ} {F : MatrixQ n} {v : ℚ}
def install1  : Box (ℕ × Store × Store × Grid × Store × Grid × Store) (ℕ × Store × Grid × Store × Store × Grid × Store) :=
  (copy Symbol).route (fun (n₀,h₀,f₀,g₀,c₀,i₀,d₀) => ((c₀,f₀),(n₀,h₀,g₀,i₀,d₀)))
    (fun (c₀,e₀) (n₀,h₀,g₀,i₀,d₀) => (n₀,h₀,g₀,c₀,e₀,i₀,d₀))
def install2  : Box (ℕ × Store × Grid × Store × Store × Grid × Store) (ℕ × Store × Grid × Store × Store × Grid × Store) :=
  (copy Symbol).route (fun (n₀,h₀,g₀,c₀,e₀,i₀,d₀) => ((h₀,e₀),(n₀,g₀,c₀,i₀,d₀)))
    (fun (h₀,r₀) (n₀,g₀,c₀,i₀,d₀) => (n₀,h₀,g₀,c₀,r₀,i₀,d₀))
def install3  : Box (ℕ × Store × Grid × Store × Store × Grid × Store) (ℕ × Store × Grid × Store × Store × Store × Grid × Store) :=
  (exec (tile addCode)).route (fun (n₀,h₀,g₀,c₀,r₀,i₀,d₀) => ((n₀,r₀,g₀,[]),(h₀,c₀,i₀,d₀)))
    (fun (n₀,r₀,g₀,t₀) (h₀,c₀,i₀,d₀) => (n₀,h₀,g₀,c₀,r₀,t₀,i₀,d₀))
def install4  : Box (ℕ × Store × Grid × Store × Store × Store × Grid × Store) (ℕ × Store × Grid × Store × Store × Grid × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,g₀,c₀,r₀,t₀,i₀,d₀) => (r₀,(n₀,h₀,g₀,c₀,t₀,i₀,d₀)))
    (fun () (n₀,h₀,g₀,c₀,t₀,i₀,d₀) => (n₀,h₀,g₀,c₀,t₀,i₀,d₀))
def install5  : Box (ℕ × Store × Grid × Store × Store × Grid × Store) (ℕ × Store × Store × Store × Grid × Store) :=
  (move (Option Bool)).route (fun (n₀,h₀,g₀,c₀,t₀,i₀,d₀) => ((g₀,i₀),(n₀,h₀,c₀,t₀,d₀)))
    (fun j₀ (n₀,h₀,c₀,t₀,d₀) => (n₀,h₀,c₀,t₀,j₀,d₀))
def install6  : Box (ℕ × Store × Store × Store × Grid × Store) (ℕ × Store × Store × Grid × Store) :=
  (move Symbol).route (fun (n₀,h₀,c₀,t₀,j₀,d₀) => ((c₀,d₀),(n₀,h₀,t₀,j₀)))
    (fun v₀ (n₀,h₀,t₀,j₀) => (n₀,h₀,t₀,j₀,v₀))
def install  :=
  install1 ▷▷ install2 ▷▷ install3 ▷▷ install4 ▷▷ install5 ▷▷ install6
def installCost (n w : ℕ) :=
  let h := 5*(w+1)
  let c := w+1
  let r := h+(c+n*n*(w+1))
  let g := n+1+(n+1)
  Box.join (Copy.time c) (Box.join (Copy.time h) (Box.join (addCostM n w) (Box.join (r) (Box.join (Copy.time g) ((Copy.time c))))))
theorem installT (hf : WL.Sized b F) (hc : Bits b (v:ℝ)) (C : Cut (Fin n))
    (j : ℕ) (τ : ℚ) (i : Grid) (d : Store) :
    let w := precision n b
    let h := header w n j τ
    let c := record w v
    let f := mcode w F
    let g := reply C
    let t := mcode w (added F C v)
    install.Runs (installCost n w) (n,h,f,g,c,i,d) (n,h,t,g++i,c++d) := by
  intro w h c f g t
  let e := c++f
  let r := h++e
  have a1 : install1.Runs (Copy.time c.length) (n,h,f,g,c,i,d) (n,h,g,c,e,i,d) := by
    unfold install1
    apply Box.wiring _ _ _ (n,h,g,i,d) (copyT c f) <;> rfl
  have a2 : install2.Runs (Copy.time h.length) (n,h,g,c,e,i,d) (n,h,g,c,r,i,d) := by
    unfold install2
    apply Box.wiring _ _ _ (n,g,c,i,d) (copyT h e) <;> rfl
  have a3 : install3.Runs (addCostM n w) (n,h,g,c,r,i,d) (n,h,g,c,r,t,i,d) := by
    unfold install3
    apply Box.wiring _ _ _ (h,c,i,d) (addT hf hc C j τ) <;> rfl
  have a4 : install4.Runs (r.length) (n,h,g,c,r,t,i,d) (n,h,g,c,t,i,d) := by
    unfold install4
    apply Box.wiring _ _ _ (n,h,g,c,t,i,d) (wipeT r) <;> rfl
  have a5 : install5.Runs (Copy.time g.length) (n,h,g,c,t,i,d) (n,h,c,t,(g++i),d) := by
    unfold install5
    apply Box.wiring _ _ _ (n,h,c,t,d) (moveT g i) <;> rfl
  have a6 : install6.Runs (Copy.time c.length) (n,h,c,t,(g++i),d) (n,h,t,(g++i),(c++d)) := by
    unfold install6
    apply Box.wiring _ _ _ (n,h,t,(g++i)) (moveT c d) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4.seqT (a5.seqT (a6)))))
  simpa only [e,r,h,c,f,g,List.length_append,lenH,lengthM,glen,record,digits_length,
    List.length_cons,List.length_nil] using! final
end GraphRegularity.Gate.Trial
