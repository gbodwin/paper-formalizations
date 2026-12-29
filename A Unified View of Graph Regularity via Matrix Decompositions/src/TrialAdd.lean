import TrialCompute
namespace GraphRegularity.Gate.Trial
open Machine Addr LearnRun Cost
variable {n b : ℕ} {F : MatrixQ n} {c : ℚ}
def addCode := bin .plus (loadM 6 0 false) (mask (Orbit.read 5) (Orbit.read 0))
def addTime (n w : ℕ) := binTime (timeM n w 6 0) (maskCost n (Orbit.cost w 5))
def addCostM (n w : ℕ) := tileCost n w (addTime n w)
def added (F : MatrixQ n) (C : Cut (Fin n)) (c : ℚ) : MatrixQ n :=
  fun p => F p + if inside C p then c else 0
theorem addT (hf : WL.Sized b F) (hc : Bits b (c:ℝ)) (C : Cut (Fin n)) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    let m := header w n j τ ++ (record w c ++ mcode w F)
    (exec (tile addCode)).Runs (addCostM n w) (n,m,reply C,[]) (n,m,reply C,mcode w (added F C c)) := by
  intro w m
  let f := fun p => Expr.binary .plus (.lit (F p)) (.lit (if inside C p then c else 0))
  have u (p) : WL.Valid b (adjOps n) (f p) :=
    ⟨⟨hf p,WL.masked hc p⟩,show 1 ≤ adjOps n by unfold adjOps;omega⟩
  have a := fill (e:=⟨m,reply C,[]⟩) (a:=addCode) (k:=addTime n w) f u (by
    intro i l t r h x y
    let e := store ⟨m,reply C,[]⟩ t
    let s := Orbit.fields n j τ ++ [c]
    have hm : e.mem = table w (s ++ Compact.matrix F) := by
      unfold e store m;rw [←Compact.matrix_eq];simp [s,header,table]
    have v := loadMT (w:=w) (e:=e) (A:=F) (a:=6) (d:=0) (far:=false) (s:=s) (t:=[]) h
      (by simp [e,store,m,s,array,header,table]) (by simp [s,Orbit.fields,posM]) x y
    exact Builds.binT .plus v (masked h (C:=C) rfl x y (Orbit.readT h hm (i:=5) rfl)
      ((Orbit.readT h hm (i:=0) rfl).mono (Orbit.limit (by decide)))))
  apply execT
  simpa only [store,List.append_nil] using! a
def blankCost (n w : ℕ) := tileCost n w (Orbit.cost w 0)
theorem blank (n b j : ℕ) (τ : ℚ) :
    let w := precision n b
    let h := header w n j τ
    (exec (tile (Orbit.read 0))).Runs (blankCost n w) (n,h,[],[])
      (n,h,[],mcode w (0 : MatrixQ n)) := by
  intro w h
  have z : Bits b ((0:ℚ):ℝ) := by rw [Rat.cast_zero];exact Bits.zero
  have a := fill (e:=⟨h,[],[]⟩) (a:=Orbit.read 0) (k:=Orbit.cost w 0)
    (n:=n) (b:=b) (fun _ => Expr.lit 0) (fun _ => ⟨z,Nat.zero_le _⟩)
    (fun _ _ _ _ v _ _ => Orbit.readT (xs:=Orbit.fields n j τ) v rfl rfl)
  apply execT
  simpa only [store,List.append_nil] using! a
end GraphRegularity.Gate.Trial
