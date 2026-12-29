import TrialVectors
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def bound (p : Bool) (n : ℕ) := if p then Algorithmic.trials n else n^2
def counterE (p : Bool) (n : ℕ) :=
  let t := Expr.binary .plus (.lit n) (.lit 1)
  if p then Expr.binary .plus (.binary .mul (.lit n) (.binary .mul t t)) (.lit 1)
  else Expr.binary .mul (.lit n) (.lit n)
def clock (p : Bool) :=
  let t := bin .plus (Orbit.read 2) (Orbit.read 1)
  (if p then bin .plus (bin .mul (Orbit.read 2) (bin .mul t t)) (Orbit.read 1)
   else bin .mul (Orbit.read 2) (Orbit.read 2)) ⋉ .save
def clockTime (n w : ℕ) :=
  let t := binTime (Orbit.cost w 2) (Orbit.cost w 1)
  binTime (binTime (Orbit.cost w 2) (binTime t t)) (Orbit.cost w 1)+saveTime w (adjOps n)+1
theorem clockT {b : ℕ} (hn : n ≤ b) (j : ℕ) (τ : ℚ) (p : Bool) :
    let w := precision n b
    let m := header w n j τ
    Key.Good w (bound p n) ∧ Within Addr.step (clockTime n w) (.go [clock p] (fresh n) ⟨m,[],[]⟩ [])
      (.go [] (fresh n) ⟨m,[],record w (bound p n)⟩ []) := by
  intro w m
  let e := (⟨m,[],[]⟩ : Env)
  have g : e.mem = table w (Orbit.fields n j τ) := rfl
  have h := (loopReady n).toReady
  have u := Orbit.readT h g (i:=1) (x:=1) rfl
  have a := Orbit.readT h g (i:=2) (x:=n) rfl
  have t := Builds.binT .plus a u
  have z : Expr.Small b (counterE p n) := by
    cases p
    · exact ⟨WL.natBit hn,WL.natBit hn⟩
    · exact ⟨⟨WL.natBit hn,⟨WL.natBit hn,WL.oneBit⟩,WL.natBit hn,WL.oneBit⟩,WL.oneBit⟩
  have l : (counterE p n).ops ≤ adjOps n := by cases p <;> simp [counterE,Expr.ops,adjOps]
  have eq : (counterE p n).value = (bound p n:ℚ) := by
    cases p <;> norm_num [counterE,Expr.value,eval,bound,Algorithmic.trials,pow_two]
  have v : Runs (clock p) (clockTime n w) (fresh n) e [] (fresh n)
      (store e (record w (counterE p n).value)) [] := by
    cases p
    · have y := (Builds.binT .mul a a).mono (show _ ≤
        binTime (binTime (Orbit.cost w 2) (binTime (binTime (Orbit.cost w 2) (Orbit.cost w 1))
          (binTime (Orbit.cost w 2) (Orbit.cost w 1)))) (Orbit.cost w 1) by unfold binTime;omega)
      exact commit y z l
    · exact commit (Builds.binT .plus (Builds.binT .mul a (Builds.binT .mul t t)) u) z l
  have sm := Expr.valBits z
  rw [eq] at sm v
  exact ⟨⟨fits_bits (sm.mono (by unfold Expr.width;gcongr)),by positivity⟩,by
    simpa only [store,e,List.append_nil] using! v []⟩
end GraphRegularity.Gate.Trial
