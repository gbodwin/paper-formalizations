import LearnCount
namespace GraphRegularity.Gate.LearnRun.Train
open Machine Addr Orbit Cost
variable {n j b : ℕ} {P : ℚ}
def initCode (flat : Bool) := each .i ((if flat then bin .div (Orbit.read 1) (Orbit.read 2) else Orbit.read 0) ⋉ .save)
def initCost (n w : ℕ) := eachTime n (binTime (Orbit.cost w 1) (Orbit.cost w 2)+saveTime w (adjOps n)+1)
def makeSeed (flat : Bool) (n : ℕ) (h : Store) := S.go [initCode flat] (fresh n) ⟨h,[],[]⟩ []
def seed (flat : Bool) (n : ℕ) : DistQ n := if flat then uniform n else 0
theorem initial (hn : n ≤ b) (j : ℕ) (P : ℚ) (f : Bool) :
    let w := precision n b
    let m := header w n j P
    Within Addr.step (initCost n w) (makeSeed f n m)
      (.go [] (fresh n) ⟨m,[],vcode w (seed f n)⟩ []) := by
  intro w m
  let e : Env := ⟨m,[],[]⟩
  suffices v : Runs (initCode f) (initCost n w) (fresh n) e [] (fresh n)
      (store e (vcode w (seed f n))) [] by
    simpa only [store,e,List.append_nil] using! v []
  rw [vcode_eq]
  unfold initCode initCost
  apply batch (n:=n) (r:=fresh n) .i rfl (by decide) rfl
  intro i t
  have h := (loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)
  have g : (store e t).mem = table w (fields n j P) := rfl
  cases f with
  | true =>
    have a := Builds.binT .div (readT h g (i:=1) (x:=1) rfl) (readT h g (i:=2) (x:=n) rfl)
    exact commit a (WL.flat_ok hn).1 ((WL.flat_ok hn).2.trans (by unfold adjOps;omega))
  | false =>
    have a := (readT h g (i:=0) (x:=0) rfl).mono (show Orbit.cost w 0 ≤
      binTime (Orbit.cost w 1) (Orbit.cost w 2) by
        have u := Orbit.limit (w:=w) (i:=0) (k:=1) (by decide)
        unfold binTime;omega)
    have u : Bits b ((0:ℚ):ℝ) := by rw [Rat.cast_zero];exact Bits.zero
    exact commit a u (Nat.zero_le _)

def probe (n : ℕ) (m : Store) := S.go [value 4] (fresh n) ⟨m,[],[]⟩ []
theorem priceT (hP : Bits b (P:ℝ)) (n j : ℕ) :
    let w := precision n b
    let m := header w n j P
    Within Addr.step (spent n w 4) (probe n m)
      (.go [] (fresh n) ⟨m,[],record w P⟩ []) := by
  intro w m
  have a := constant (xs:=fields n j P) (n:=n) (i:=4) (e:=⟨m,[],[]⟩) rfl rfl hP
  simpa only [store,List.append_nil] using! a []
end GraphRegularity.Gate.LearnRun.Train
