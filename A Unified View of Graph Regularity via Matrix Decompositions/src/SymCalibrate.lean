import SymScan
import CalibrationOrdered
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
def target (A : MatrixQ n) (a C ε : ℚ) := 4*a*ε*(C*((∑ p, A p)+∑ i, A (i,i)))
theorem target_eq {G : Graph (Fin n)} (hg : pack A = G.adj) (a C ε : ℚ) :
    (target A a C ε:ℝ) = 2*Calibration.tolerance G a C ε := by
  simp [target,Calibration.tolerance,Calibration.W,Calibrated.weight,←hg,GraphRegularity.total,pack]
  ring
def expr (A : MatrixQ n) (a C ε : ℚ) : Expr :=
  .binary .mul (.binary .mul (.binary .mul (.lit 4) (.lit a)) (.lit ε))
    (.binary .mul (.lit C) (.binary .plus (sumE A) (diagE A)))
def code := bin .mul (bin .mul (bin .mul (Orbit.read 7) (Orbit.read 5)) (Orbit.read 4))
    (bin .mul (Orbit.read 6) (bin .plus sumAll diag))
def cost (n w : ℕ) :=
  let c := Orbit.cost w
  binTime (binTime (binTime (c 7) (c 5)) (c 4))
    (binTime (c 6) (binTime (sumTimeA n w) (diagTime n w))) + saveTime w (adjOps n) + 1
theorem value (A : MatrixQ n) (a C ε : ℚ) : (expr A a C ε).value = target A a C ε := by
  simp [expr,sumE,diagE,Expr.value,eval,Machine.collected,target,Fintype.sum_prod_type]
theorem small (h : WL.Sized b A) (ha : Bits b (a:ℝ)) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ))
    (hb : 4 ≤ b) : WL.Valid b (adjOps n) (expr A a C ε) := by
  have s := Machine.collectBudget (n:=n) (b:=b) (k:=n)
    (fun i => Machine.collect fun j => Expr.lit (A (i,j))) (fun i => by
      simpa using Machine.collectBudget (n:=n) (k:=0) (b:=b)
        (fun j => Expr.lit (A (i,j))) (fun _ => ⟨h _,le_rfl⟩))
  have d := Machine.collectBudget (n:=n) (b:=b) (k:=0)
    (fun i => Expr.lit (A (i,i))) (fun _ => ⟨h _,le_rfl⟩)
  refine ⟨⟨⟨⟨show Bits b ((4:ℚ):ℝ) by simpa using WL.natBit hb,ha⟩,he⟩,hc,s.1,d.1⟩,?_⟩
  have v : (sumE A).ops ≤ n*(n+1) := s.2
  have t : (diagE A).ops ≤ n := by simpa [diagE] using d.2
  simp only [expr,Expr.ops,adjOps,pairOps]
  nlinarith
theorem evaluate (h : WL.Sized b A) (ha : Bits b (a:ℝ)) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ))
    (hb : 4 ≤ b) (j : ℕ) :
    let w := precision n b
    let m := table w (spec n j a C ε) ++ mcode w A
    (exec (code ⋉ .save)).Runs (cost n w) (n,m,[],[]) (n,m,[],record w (target A a C ε)) := by
  intro w m
  let e : Env := ⟨m,[],[]⟩
  have l : e.mem = table w (spec n j a C ε ++ Compact.matrix A) := by
    unfold e m;rw [←Compact.matrix_eq];simp [table]
  have t := (loopReady n).toReady
  have f := Orbit.readT t l (i:=7) (x:=4) rfl
  have u := Orbit.readT t l (i:=5) (x:=a) rfl
  have g := Orbit.readT t l (i:=6) (x:=C) rfl
  have r := Orbit.readT t l (i:=4) (x:=ε) rfl
  have s := sumAllT (e:=e) (w:=w) (j:=j) (ε:=ε) (a:=a) (C:=C) (A:=A) rfl
  have d := diagT (e:=e) (w:=w) (j:=j) (ε:=ε) (a:=a) (C:=C) (A:=A) rfl
  have v := Builds.binT .mul (Builds.binT .mul (Builds.binT .mul f u) r)
    (Builds.binT .mul g (Builds.binT .plus s d))
  have y := small h ha hc he hb
  have z := commit v y.1 y.2
  have eq : (Expr.binary .mul (.binary .mul (.binary .mul (.lit 4) (.lit a)) (.lit ε))
      (.binary .mul (.lit C) (.binary .plus (sumE A) (diagE A)))).value = target A a C ε := value _ _ _ _
  rw [eq] at z
  apply execT
  simpa only [e,store,List.append_nil] using! z
end GraphRegularity.Gate.Trial.Symmetric
