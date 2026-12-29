import TrialMatrix
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {n b k : ℕ} {x z : DistQ n}
def playProgram := exec Orbit.Play.program
theorem playT (hn : n ≤ b) (hx : WL.Scores k x) (hk : k ≤ b) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    let m := header w n j τ ++ vcode w x
    playProgram.Runs (Orbit.Play.time n w) (n,m,[],[]) (n,m,[],vcode w (playQ x)) := by
  intro w m
  have h := Orbit.Play.execute hn (hx.bits hk) (Pass.positive hx)
    (j:=j) (P:=τ) (e:=⟨m,[],[]⟩) (input_eq _ _ _ _).symm
  apply execT
  simpa only [store,List.append_nil] using! h
def writeW := exec (each .i (weight .i ⋉ .save))
def weightCost (n w : ℕ) := eachTime n (weightTime n w + saveTime w (adjOps n)+1)
theorem writeWT (hn : n ≤ b) (hz : WL.Sized b z) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    let m := header w n j τ ++ vcode w z
    writeW.Runs (weightCost n w) (n,m,[],[]) (n,m,[],vcode w (weightsQ z)) := by
  intro w m
  let e : Env := ⟨m,[],[]⟩
  have a := batch (n:=n) (r:=fresh n) (e:=e) .i rfl (by decide) rfl
    (fun i => record w (weightsQ z i)) (a:=weight .i ⋉ .save)
    (k:=weightTime n w+saveTime w (adjOps n)+1) (by
      intro i t
      have h := (loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)
      have u := weightT (i:=i) (u:=.i) (w:=w) (t:=[]) (e:=store e t)
        (j:=j) (τ:=τ) (z:=z) h (by simp [store,e,m,input_eq,show table w []=[] from rfl])
        ⟨rfl,by decide,by decide⟩
      exact commit u (WL.weight_ok hn hz i).1 (show 2 ≤ adjOps n by unfold adjOps;omega))
  rw [←vcode_eq] at a
  apply execT
  simpa only [store,e,List.append_nil] using! a
end GraphRegularity.Gate.Trial
