import TrialCompute
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {n b w j : ℕ} {A : MatrixQ n} {τ : ℚ} {e : Env} {C : Cut (Fin n)}
def priceCode := Addr.total .i (Orbit.read 0) (Addr.total .j (Orbit.read 0)
  (mask (loadM 5 0 false) (Orbit.read 0)))
def unitCost (n w : ℕ) := timeM n w 5 0+Orbit.cost w 0
def priceCost (n w : ℕ) := sumTime n (Orbit.cost w 0)
  (sumTime n (Orbit.cost w 0) (maskCost n (unitCost n w)))
theorem priceT (hm : e.mem=header w n j τ ++ mcode w A) (hg : e.grid=reply C) :
    Builds (fresh n) e w priceCode (priceCost n w) (WL.readE A C) := by
  have h : e.mem=table w (Orbit.fields n j τ ++ Compact.matrix A) := by
    rw [hm,←Compact.matrix_eq];simp [header,table]
  have t := (loopReady n).toReady
  apply totalT .i rfl (by decide) rfl (Orbit.readT t h (i:=0) rfl)
  intro i
  have u := t.set .i i.val (by decide) (by decide) (by decide)
  apply totalT .j rfl (by decide) rfl (Orbit.readT u h (i:=0) rfl)
  intro l
  have v := u.set .j l.val (by decide) (by decide) (by decide)
  have f : Ref (put (put (fresh n) .i i.val) .j l.val) .i i := ⟨rfl,by decide,by decide⟩
  have g : Ref (put (put (fresh n) .i i.val) .j l.val) .j l := ⟨rfl,by decide,by decide⟩
  have a := loadMT (e:=e) (w:=w) (A:=A) (a:=5) (d:=0) (far:=false)
    (s:=Orbit.fields n j τ) (t:=[]) v (by simp [hm,array,header,table]) (by simp [Orbit.fields,posM]) f g
  exact masked v hg f g (a.mono (Nat.le_add_right _ _))
    ((Orbit.readT v h (i:=0) rfl).mono (Nat.le_add_left _ _))
def rate (n w : ℕ) := priceCost n w+saveTime w (adjOps n)+1
theorem score (ha : WL.Sized b A) (C : Cut (Fin n)) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    let m := header w n j τ ++ mcode w A
    (exec (priceCode ⋉ .save)).Runs (rate n w) (n,m,reply C,[]) (n,m,reply C,record w (read A C)) := by
  intro w m
  have p := priceT (A:=A) (w:=w) (j:=j) (τ:=τ) (C:=C) (e:=⟨m,reply C,[]⟩) rfl rfl
  have u := WL.read_ok ha C
  have g := commit p u.1 (u.2.trans (show WL.sumOps n ≤ adjOps n by
    unfold WL.sumOps adjOps pairOps;nlinarith))
  rw [WL.read_value] at g
  apply execT
  simpa only [store,List.append_nil] using! g
end GraphRegularity.Gate.Trial
