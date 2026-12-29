import TrialMatrix
namespace GraphRegularity.Gate.Trial
open Addr Machine Cost LearnRun
variable {n b j : ℕ} {z y : DistQ n} {τ : ℚ}
def divide := bin .div (loadV 5 1 .i) (weight .i)
def divCost (n w : ℕ) := binTime (timeV n w 5 1) (weightTime n w)
def quotE (z y : DistQ n) (i : Fin n) := Expr.binary .div (.lit (y i)) (WL.weightE z i)
def computeVec (c : Cmd) : Box (ℕ × Store) (ℕ × Store) where
  S := Calc.State
  start v := Calc.start c v.1 v.2
  step := Calc.step
  out
    | .done n y => some (n,y)
    | _ => none
def lossCost (n w : ℕ) := Calc.price n w (divCost n w) (5*(w+1)+(n*(w+1)+n*(w+1)))
theorem lossT (hn : n ≤ b) (hz : WL.Sized b z) (hy : WL.Sized b y) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    (computeVec divide).Runs (lossCost n w) (n,header w n j τ ++ (vcode w z ++ vcode w y))
      (n,vcode w (loss (weightsQ z) y)) := by
  intro w
  let m := Orbit.input w j τ z ++ vcode w y
  have u (i : Fin n) : WL.Valid b (adjOps n) (quotE z y i) :=
    ⟨⟨hy i,(WL.weight_ok hn hz i).1⟩,show 3 ≤ adjOps n by unfold adjOps;omega⟩
  have v := Calc.run (c:=divide) (m:=m) (k:=divCost n w) (quotE z y) u (by
    intro i t
    let e : Env := ⟨m,[],t⟩
    have h := (loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)
    have f : Ref (put (fresh n) .i i.val) .i i := ⟨rfl,by decide,by decide⟩
    have a := loadVT (a:=5) (d:=1) (e:=e) (x:=y) (w:=w) (s:=prefixData j τ z) (t:=[]) h
      (by simp [e,m,Orbit.input,prefixData,table]) (by simp [prefixData,Orbit.fields,Addr.row];omega) f
    exact Builds.binT .div a (weightT (e:=e) (z:=z) (j:=j) (τ:=τ) (t:=Addr.row y) h rfl f))
  simp only [m,input_eq,List.length_append,lenH,lenX,List.append_assoc] at v
  exact ⟨_,v,rfl,rfl⟩
theorem updateT {x a : DistQ n} {k t : ℕ} (hx : WL.Scores k x) (hk : k ≤ b)
    (hp : WL.Sized b z) (hz : ∀ i, 0 ≤ z i) (ha : WL.Scores t a) (ht : t ≤ b) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    (computeVec LearnRun.update).Runs (Calc.stepCost n w)
      (n,header w n j τ ++ (vcode w x ++ (vcode w z ++ vcode w a)))
      (n,vcode w (stepQ x z a)) := by
  have v := Calc.advance hx hk hp hz ha ht j τ
  simp only [input_eq,List.append_assoc] at v
  exact ⟨_,v,rfl,rfl⟩
end GraphRegularity.Gate.Trial
