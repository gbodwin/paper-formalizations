import SymRead
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}

def spec (n j : ℕ) (a C ε : ℚ) : List ℚ := [0,1,n,j,ε,a,C,4]
def diagonal (a d : ℕ) (far : Bool) :=
  (startM a d far ⋉ Addr.scale .i ⋉ .add .i .ptr) ⋉ .load
section
variable {a d : ℕ} {r : Bank} {e : Env} {i : Fin n}
theorem diagonalT {A : MatrixQ n} {s t : List ℚ} {far : Bool}
    (h : Ready n r) (hm : e.mem = array w s A (table w t))
    (hl : s.length=posM n a d far) (hi : Ref r .i i) :
    Builds r e w (diagonal a d far) (timeM n w a d) (.lit (A (i,i))) := by
  have l := (startT h a d far).seq ((scaled r .i hi.ok hi.free h.ht).seq (plus r .i hi.ok))
  rw [h.hn,hi.val] at l
  have g : At (Compact.matrix A ++ t) (i.val*n+i.val) (A (i,i)) := by
    rw [At,List.getElem?_append_left (by
      rw [Compact.matrix_len]
      have u := Nat.mul_le_mul_right n (show i.val+1 ≤ n from i.isLt)
      rw [Nat.succ_mul] at u;omega)]
    exact At.flat (fun i => Addr.row fun j => A (i,j)) (x:=i) (by simp [At])
      (by simp [Addr.row]) (atRange (fun j => A (i,j)) i)
  apply (before h (w:=w) (s:=s) (by rw [hm,array,← Compact.matrix_eq];simp [table]) l hl g).mono
  have u : posM n a d far ≤ a+d*n+n*n := by unfold posM;split <;> omega
  unfold timeM readTime readCost scaleTime loopTime addCost
  gcongr <;> omega
end
variable {e : Env}
def sumAll := Addr.total .i (Orbit.read 0) (Addr.total .j (Orbit.read 0) (loadM 8 0 false))
def sumTimeA (n w : ℕ) := sumTime n (Orbit.cost w 0) (sumTime n (Orbit.cost w 0) (timeM n w 8 0))
def sumE (A : MatrixQ n) := Machine.collect fun i => Machine.collect fun j => Expr.lit (A (i,j))
theorem sumAllT (hm : e.mem=table w (spec n j a C ε) ++ mcode w A) :
    Builds (fresh n) e w sumAll (sumTimeA n w) (sumE A) := by
  have h : e.mem=table w (spec n j a C ε ++ Compact.matrix A) := by
    rw [hm,←Compact.matrix_eq];simp [table]
  have t := (loopReady n).toReady
  apply totalT .i rfl (by decide) rfl (Orbit.readT t h (i:=0) rfl)
  intro i
  have u := t.set .i i.val (by decide) (by decide) (by decide)
  apply totalT .j rfl (by decide) rfl (Orbit.readT u h (i:=0) rfl)
  intro l
  have v := u.set .j l.val (by decide) (by decide) (by decide)
  exact loadMT (e:=e) (w:=w) (A:=A) (a:=8) (d:=0) (far:=false)
    (s:=spec n j a C ε) (t:=[]) v (by simp [hm,array,table]) (by simp [spec,posM])
    ⟨rfl,by decide,by decide⟩ ⟨rfl,by decide,by decide⟩
def diag := Addr.total .i (Orbit.read 0) (diagonal 8 0 false)
def diagTime (n w : ℕ) := sumTime n (Orbit.cost w 0) (timeM n w 8 0)
def diagE (A : MatrixQ n) := Machine.collect fun i => Expr.lit (A (i,i))
theorem diagT (hm : e.mem=table w (spec n j a C ε) ++ mcode w A) :
    Builds (fresh n) e w diag (diagTime n w) (diagE A) := by
  have h : e.mem=table w (spec n j a C ε ++ Compact.matrix A) := by
    rw [hm,←Compact.matrix_eq];simp [table]
  have t := (loopReady n).toReady
  apply totalT .i rfl (by decide) rfl (Orbit.readT t h (i:=0) rfl)
  intro i
  have u := t.set .i i.val (by decide) (by decide) (by decide)
  exact diagonalT (e:=e) (w:=w) (A:=A) (a:=8) (d:=0) (far:=false)
    (s:=spec n j a C ε) (t:=[]) u (by simp [hm,array,table]) (by simp [spec,posM]) ⟨rfl,by decide,by decide⟩
end GraphRegularity.Gate.Trial.Symmetric
