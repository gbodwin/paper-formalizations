import SelectUnary
namespace GraphRegularity.Gate.Select
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
def totalCode := Addr.total .i zero (getV 0 .i) ⋉ .save
def totalCost (n w : ℕ) := sumTime n (cap n w) (cap n w) + saveTime w (Rank.ops n)+1
def precision (n b u : ℕ) := Pack.Wd n (b+u)
def state (n : ℕ) (m : Store) := S.go [totalCode] (fresh n) ⟨m,[],[]⟩ []
theorem totalT (b : ℕ) (A : QMat n) (d : Fin n → ℕ) :
    let w := precision n b (W d)
    let m := Pack.mem A d w
    Key.Good w (W d) ∧ Within Addr.step (totalCost n w) (state n m)
      (.go [] (fresh n) ⟨m,[],record w (W d)⟩ []) := by
  intro w m
  let e : Env := ⟨m,[],[]⟩
  let v := fun i : Fin n => Expr.lit (costsQ d i)
  have hm : e.mem = table w (cells (Rank.data A d)) := rfl
  have a := (loopReady n).toReady
  have t := Addr.totalT .i a.hn (by decide) rfl (zeroT a hm) v (k:=cap n w) (a:=getV 0 .i)
    (fun i => vectorT (a.set .i i.val (by decide) (by decide) (by decide)) hm
      (t:=0) (v:=costsQ d) rfl (by decide) (i:=i) ⟨by simp [put],by decide,by decide⟩)
  have u := collectBudget (n:=n) (b:=b+W d) (k:=0) v (fun i =>
    ⟨WL.natBit ((Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left (W d) b)),le_rfl⟩)
  have bound : (Machine.collect v).ops ≤ Rank.ops n := by
    have l : (Machine.collect v).ops ≤ n := by simpa using u.2
    unfold Rank.ops;omega
  have eq : (Machine.collect v).value = (W d:ℚ) := by simp [collected,v,Expr.value,W,costsQ]
  have g := commit t u.1 bound
  dsimp only at g
  rw [eq] at g
  refine ⟨⟨fits_bits (WL.natBit (show W d ≤ Expr.width (Rank.ops n) (b+W d) by
    unfold Expr.width;omega)),by positivity⟩,?_⟩
  simpa only [store,e,List.append_nil] using! g []
end GraphRegularity.Gate.Select
