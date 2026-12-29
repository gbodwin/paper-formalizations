import TrialSearch
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
variable {w b : ℕ} {e : Env} {ε : ℚ}
def sumAll := Addr.total .i (Orbit.read 0) (Addr.total .j (Orbit.read 0) (loadM 5 0 false))
def sumTimeA (n w : ℕ) := sumTime n (Orbit.cost w 0) (sumTime n (Orbit.cost w 0) (timeM n w 5 0))
def massE (A : MatrixQ n) := Machine.collect fun i => Machine.collect fun j => Expr.lit (A (i,j))
theorem sumAllT (hm : e.mem=header w n (8*κ) ε ++ mcode w A) :
    Builds (fresh n) e w sumAll (sumTimeA n w) (massE A) := by
  have h : e.mem=table w (Orbit.fields n (8*κ) ε ++ Compact.matrix A) := by
    rw [hm,←Compact.matrix_eq];simp [header,table]
  have t := (loopReady n).toReady
  apply totalT .i rfl (by decide) rfl (Orbit.readT t h (i:=0) rfl)
  intro i
  have u := t.set .i i.val (by decide) (by decide) (by decide)
  apply totalT .j rfl (by decide) rfl (Orbit.readT u h (i:=0) rfl)
  intro l
  have v := u.set .j l.val (by decide) (by decide) (by decide)
  exact loadMT (e:=e) (w:=w) (A:=A) (a:=5) (d:=0) (far:=false)
    (s:=Orbit.fields n (8*κ) ε) (t:=[]) v (by simp [hm,array,header,table]) (by simp [Orbit.fields,posM])
    ⟨rfl,by decide,by decide⟩ ⟨rfl,by decide,by decide⟩
def tolCode :=
  let d := bin .plus (Orbit.read 1) (Orbit.read 1)
  bin .div (bin .mul (Orbit.read 4) (bin .div sumAll d)) (bin .plus (Orbit.read 3) d)
def tolTime (n w : ℕ) :=
  let d := binTime (Orbit.cost w 1) (Orbit.cost w 1)
  binTime (binTime (Orbit.cost w 4) (binTime (sumTimeA n w) d)) (binTime (Orbit.cost w 3) d)
def tolE (A : MatrixQ n) (ε : ℚ) (κ : ℕ) :=
  let d := Expr.binary .plus (.lit 1) (.lit 1)
  Expr.binary .div (.binary .mul (.lit ε) (.binary .div (massE A) d)) (.binary .plus (.lit ↑(8*κ : ℕ)) d)
theorem tolEq (A : MatrixQ n) (ε : ℚ) (κ : ℕ) : (tolE A ε κ).value = threshold A ε κ := by
  simp only [tolE,massE,threshold,Expr.value,eval,collected,Fintype.sum_prod_type]
  push_cast
  congr 1 <;> ring
theorem tolSmall (ha : WL.Sized b A) (he : Bits b (ε:ℝ)) (hj : 8*κ ≤ b) :
    WL.Valid b (adjOps n) (tolE A ε κ) := by
  have s := Machine.collectBudget (n:=n) (b:=b) (k:=n)
    (fun i => Machine.collect fun j => Expr.lit (A (i,j))) (fun i => by
      simpa using Machine.collectBudget (k:=0) (b:=b) (fun j => Expr.lit (A (i,j)))
        (fun j => ⟨ha _,le_rfl⟩))
  refine ⟨⟨⟨he,s.1,WL.oneBit,WL.oneBit⟩,WL.natBit hj,WL.oneBit,WL.oneBit⟩,?_⟩
  have t : (massE A).ops ≤ n*(n+1) := s.2
  simp only [tolE,Expr.ops,adjOps,pairOps]
  nlinarith
end GraphRegularity.Gate.Trial
