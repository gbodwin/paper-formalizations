import TrialVectors
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {n b k : ℕ} {x z : DistQ n}
def tryPlay1  : Box (ℕ × Store × Store) (ℕ × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,x₀) => ((x₀,[]),(n₀,h₀)))
    (fun (x₀,d₀) (n₀,h₀) => (n₀,h₀,x₀,d₀))
def tryPlay2  : Box (ℕ × Store × Store × Store) (ℕ × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,x₀,d₀) => ((h₀,d₀),(n₀,x₀)))
    (fun (h₀,e₀) (n₀,x₀) => (n₀,h₀,x₀,e₀))
def tryPlay3  : Box (ℕ × Store × Store × Store) (ℕ × Store × Store × Store × Store) :=
  (playProgram).route (fun (n₀,h₀,x₀,e₀) => ((n₀,e₀,[],[]),(h₀,x₀)))
    (fun (n₀,e₀,_,z₀) (h₀,x₀) => (n₀,h₀,x₀,e₀,z₀))
def tryPlay4  : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,x₀,e₀,z₀) => (e₀,(n₀,h₀,x₀,z₀)))
    (fun () (n₀,h₀,x₀,z₀) => (n₀,h₀,x₀,z₀))
def tryPlay  :=
  tryPlay1 ▷▷ tryPlay2 ▷▷ tryPlay3 ▷▷ tryPlay4
def tryPlayCost (n w : ℕ) :=
  let h := 5*(w+1)
  let xc := n*(w+1)
  let e := h+n*(w+1)
  Box.join (Copy.time xc) (Box.join (Copy.time h) (Box.join (Orbit.Play.time n w) ((e))))
theorem tryPlayT (hn : n ≤ b) (hx : WL.Scores k x) (hk : k ≤ b) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    let h := header w n j τ
    let xc := vcode w x
    let zc := vcode w (playQ x)
    tryPlay.Runs (tryPlayCost n w) (n,h,xc) (n,h,xc,zc) := by
  intro w h xc zc
  let e := h++xc
  have a1 : tryPlay1.Runs (Copy.time xc.length) (n,h,xc) (n,h,xc,xc) := by
    unfold tryPlay1
    apply Box.wiring _ _ _ (n,h) (cloneT xc) <;> rfl
  have a2 : tryPlay2.Runs (Copy.time h.length) (n,h,xc,xc) (n,h,xc,e) := by
    unfold tryPlay2
    apply Box.wiring _ _ _ (n,xc) (copyT h xc) <;> rfl
  have a3 : tryPlay3.Runs (Orbit.Play.time n w) (n,h,xc,e) (n,h,xc,e,zc) := by
    unfold tryPlay3
    apply Box.wiring _ _ _ (h,xc) (playT hn hx hk j τ) <;> rfl
  have a4 : tryPlay4.Runs (e.length) (n,h,xc,e,zc) (n,h,xc,zc) := by
    unfold tryPlay4
    apply Box.wiring _ _ _ (n,h,xc,zc) (wipeT e) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4)))
  simpa only [e,h,xc,List.length_append,lenH,lenX] using! final
end GraphRegularity.Gate.Trial
