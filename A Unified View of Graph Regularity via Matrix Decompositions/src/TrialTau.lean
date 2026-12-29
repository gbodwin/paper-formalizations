import TrialTolerance
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
variable {ε : ℚ}
def tauCost (n w : ℕ) := tolTime n w+saveTime w (adjOps n)+1
theorem tauT {b : ℕ} (ha : WL.Sized b A) (he : Bits b (ε:ℝ)) (hj : 8*κ ≤ b) :
    let w := precision n b
    let m := header w n (8*κ) ε ++ mcode w A
    (exec (tolCode ⋉ .save)).Runs (tauCost n w) (n,m,[],[])
      (n,m,[],record w (threshold A ε κ)) := by
  intro w m
  let e : Env := ⟨m,[],[]⟩
  have h : e.mem=table w (Orbit.fields n (8*κ) ε ++ Compact.matrix A) := by
    unfold e m;rw [←Compact.matrix_eq];simp [header,table]
  have t := (loopReady n).toReady
  have a := Orbit.readT t h (i:=1) (x:=1) rfl
  have d := Builds.binT .plus a a
  have l := Orbit.readT t h (i:=3) (x:=↑(8*κ : ℕ)) rfl
  have r := Orbit.readT t h (i:=4) (x:=ε) rfl
  have s := sumAllT (e:=e) (w:=w) (κ:=κ) (ε:=ε) (A:=A) rfl
  have v : Builds (fresh n) e w tolCode (tolTime n w) (tolE A ε κ) :=
    Builds.binT .div (Builds.binT .mul r (Builds.binT .div s d)) (Builds.binT .plus l d)
  have u := tolSmall ha he hj
  have g := commit v u.1 u.2
  rw [tolEq] at g
  apply execT
  simpa only [e,store,List.append_nil] using! g
def toleranceBits (n k κ : ℕ) := WL.tauBits n k κ
theorem scaleBound (n k κ : ℕ) : k ≤ toleranceBits n k κ := by
  unfold toleranceBits WL.tauBits Expr.width WL.initialBits;omega
theorem tauBound (ha : WL.Sized k A) (he : Bits k (ε:ℝ)) (κ : ℕ) :
    Bits (toleranceBits n k κ) (threshold A ε κ:ℝ) := by
  rw [←WL.tau_eq]
  have u := WL.tau_ok κ ha he
  exact (Expr.valBits u.1).mono (by unfold toleranceBits WL.tauBits Expr.width;gcongr;exact u.2)
theorem roomK (n k κ : ℕ) : k ≤ bits n k κ :=
  ((Nat.le_add_right k 4).trans (WL.slate_room n k).hk).trans (large _ _ _)
theorem roomJ (n k κ : ℕ) : 8*κ ≤ bits n k κ := largeJ _ _ _
end GraphRegularity.Gate.Trial
