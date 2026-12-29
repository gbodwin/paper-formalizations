import TrialBudget
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {n b : ℕ} {τ v : ℚ}
def sign : Box Store Bool where
  S := Axis.Sign.State
  start a := .scan a false
  step := Axis.Sign.step
  out
    | .done s _ => some (!s)
    | _ => none
def compareCode := bin .minus (bin .plus (Orbit.read 4) (Orbit.read 4)) (Orbit.read 5)
def cmpCost (n w : ℕ) :=
  binTime (binTime (Orbit.cost w 4) (Orbit.cost w 4)) (Orbit.cost w 5)+saveTime w (adjOps n)+1
theorem compareT (ht : Bits b (τ:ℝ)) (hv : Bits b (v:ℝ)) (n j : ℕ) :
    let w := precision n b
    let h := header w n j τ ++ record w v
    let d := record w (τ+τ-v)
    (exec (compareCode ⋉ .save)).Runs (cmpCost n w) (n,h,[],[]) (n,h,[],d) ∧
    sign.Runs (w+1) d (decide (v ≤ 2*τ)) := by
  intro w h d
  let e : Env := ⟨h,[],[]⟩
  have l : e.mem = table w (Orbit.fields n j τ ++ [v]) := by simp [e,h,header,table]
  have a := Orbit.readT (loopReady n).toReady l (i:=4) (x:=τ) rfl
  have c := Orbit.readT (loopReady n).toReady l (i:=5) (x:=v) rfl
  let f := Expr.binary .minus (.binary .plus (.lit τ) (.lit τ)) (.lit v)
  have u : WL.Valid b (adjOps n) f := ⟨⟨⟨ht,ht⟩,hv⟩,show 2 ≤ adjOps n by unfold adjOps;omega⟩
  have p := commit (Builds.binT .minus (Builds.binT .plus a a) c) u.1 u.2
  have z : Fits w (rep (τ+τ-v)) :=
    fits_bits ((Expr.valBits u.1).mono (by unfold Expr.width;gcongr;exact u.2))
  constructor
  · apply execT
    simpa only [store,e,List.append_nil] using! p
  · refine ⟨_,.exactT (Axis.Sign.read z),rfl,?_⟩
    by_cases hh : v ≤ τ+τ
    · simp [sign,sub_neg,two_mul,hh,not_lt.mpr hh]
    · simp [sign,sub_neg,two_mul,hh,lt_of_not_ge hh]
end GraphRegularity.Gate.Trial
