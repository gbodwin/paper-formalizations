import TrialBudget
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {n b : ℕ} {τ : ℚ}
def quarter (s : Bool) :=
  let t := bin .plus (Orbit.read 1) (Orbit.read 1)
  bin .div (if s then bin .minus (Orbit.read 0) (Orbit.read 4) else Orbit.read 4) (bin .plus t t)
def factorCode (p s : Bool) := (if p then Orbit.read 0 else quarter s) ⋉ .save
def qCost (w : ℕ) :=
  let t := binTime (Orbit.cost w 1) (Orbit.cost w 1)
  binTime (binTime (Orbit.cost w 0) (Orbit.cost w 4)) (binTime t t)
def fCost (n w : ℕ) := qCost w+saveTime w (adjOps n)+1
def factorBox : Box (ℕ × Store × Bool × Bool) (ℕ × Store × Bool × Store) :=
  { S := S × Bool
    start := fun (n,h,p,s) => (.go [factorCode p s] (fresh n) ⟨h,[],[]⟩ [],p)
    step := fun v => (Addr.step v.1).map (fun t => (t,v.2))
    out := fun
      | (.go [] r ⟨h,[],c⟩ [],p) => some (r .size,h,p,c)
      | _ => none }
theorem factorT (ht : Bits b (τ:ℝ)) (n j : ℕ) (v : ℚ) :
    let w := precision n b
    let h := header w n j τ
    let p := decide (|v| ≤ 2*τ)
    factorBox.Runs (fCost n w) (n,h,p,decide (v<0)) (n,h,p,record w (factorQ τ v)) := by
  intro w h p
  let e : Env := ⟨h,[],[]⟩
  have l : e.mem = table w (Orbit.fields n j τ) := rfl
  have a := Orbit.readT (loopReady n).toReady l (i:=4) (x:=τ) rfl
  have z := Orbit.readT (loopReady n).toReady l (i:=0) (x:=0) rfl
  have c := Orbit.readT (loopReady n).toReady l (i:=1) (x:=1) rfl
  have zero : Bits b ((0:ℚ):ℝ) := by rw [Rat.cast_zero];exact Bits.zero
  let d := Expr.binary .plus (.lit 1) (.lit 1)
  let x := if decide (v<0) then Expr.binary .minus (.lit 0) (.lit τ) else .lit τ
  let f := if p then Expr.lit 0 else Expr.binary .div x (.binary .plus d d)
  have sm : Expr.Small b x := by unfold x;split;exact ⟨zero,ht⟩;exact ht
  have st : Expr.Small b d := ⟨WL.oneBit,WL.oneBit⟩
  have small : Expr.Small b f := by unfold f;split;exact zero;exact ⟨sm,st,st⟩
  have size : f.ops ≤ adjOps n := by
    unfold f x d
    split_ifs <;> simp [Expr.ops,adjOps]
  have eq : f.value = factorQ τ v := by
    simp only [factorQ,f,p,x,d,decide_eq_true_eq]
    by_cases h : |v| ≤ 2*τ
    · simp [h,Expr.value]
    rcases lt_or_ge v 0 with a|a
    · norm_num [h,a,not_le.mpr a,Expr.value,eval]
    · norm_num [h,a,not_lt.mpr a,Expr.value,eval]
  have g : Builds (fresh n) e w (if p then Orbit.read 0 else quarter (decide (v<0))) (qCost w) f := by
    have t := Builds.binT .plus c c
    unfold f
    split
    · exact z.mono (by dsimp only [qCost,binTime];omega)
    · unfold quarter x
      apply Builds.binT .div _ (Builds.binT .plus t t)
      split
      · exact Builds.binT .minus z a
      · exact a.mono (by unfold binTime;omega)
  have u := (commit g small size []).lift (g:=factorBox.step) (fun i => (i,p))
    (by intro i j r;simp only [factorBox,r,Option.map_some])
  rw [eq] at u
  simp only [store,e,List.append_nil] at u
  exact ⟨_,u,rfl,rfl⟩
end GraphRegularity.Gate.Trial
