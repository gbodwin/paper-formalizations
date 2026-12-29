import PartBatch
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
variable {F : Solver}
open Select (precision state cost countT cleanup gridLen)
def stage (n b s D U : ℕ) :=
  n*(n+2)+1 + (cycles n b s D U + (cleanup n D + (Rank.budget n b D+1)+1)+1)
def budget (n b s D U : ℕ) := Select.cost n (Select.precision n b D) D+(stage n b s D U+1)
def start (α : Type) (n : ℕ) (m : Store) := @State.count α (.sum (Select.state n m))
def result (α : Type) (b : ℕ) (A : QMat n) (d : Fin n → ℕ) (p : Option (Pair n)) :=
  let w := Select.precision n b (W d)
  @State.done α n ((W d)^2*n^2) (Pack.mem A d w)
    (p.map fun C => (Level.encode C,record w (Rank.score A d C)))
theorem positive (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p)
    (hf : Accept F L A d (Select.precision n b (W d)) s U)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s) :
    let w := Select.precision n b (W d)
    let o := LP.adapter (asLP L)
    Within (step F) (stage n b s (W d) U)
      (.grid (W d) (Pack.mem A d w) (.row n 0 0 []))
      (result F.S b A d (some (PositiveSelector.winner o A d))) := by
  intro w o
  let m := Pack.mem A d w
  let c := (W d)^2*n^2
  let l := PositiveSelector.pool o A d
  have p := (Select.Diagonal.generate n).lift (g:=step F) (.grid (W d) m)
    (by intro i j e;simp only [step,e])
  have t := batch h hf hs [] 0
  unfold Batch.Executes at t
  simp only [List.append_nil,zero_add] at t
  have a := t.lift (g:=step F) State.run (by intro i j e;simp only [step,e])
  have u := dropT F n (W d) (2*n) c m (Pack.grid n) (Level.masks l).reverse []
  rw [gridLen,List.length_reverse,Rank.sizeList,List.reverse_reverse,List.append_nil] at u
  have le : l.length ≤ 2*n*c := PositiveSelector.count o A d
  have v := u.mono (show _ ≤ cleanup n (W d) by unfold cleanup;gcongr)
  have k := (Rank.machine h hn d l).mono (show _ ≤ Rank.budget n b (W d) by
    unfold Rank.budget Rank.time;gcongr)
  have z := k.lift (g:=step F) (.rank c) (by intro i j e;simp only [step,e])
  exact p.trans (.cons rfl (a.trans (.cons rfl (v.trans (z.trans (.one rfl))))))
theorem run (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p)
    (hf : Accept F L A d (Select.precision n b (W d)) s U)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s) :
    let m := Pack.mem A d (Select.precision n b (W d))
    (Trace.advance (step F))^[budget n b s (W d) U] (start F.S n m) =
      result F.S b A d (PositiveSelector.select (LP.adapter (asLP L)) A d) := by
  intro m
  have a := (Select.countT b A d).lift (g:=step F) State.count (by intro i j e;simp only [step,e])
  unfold PositiveSelector.select
  apply Within.run _ rfl
  refine a.trans ?_
  cases eq : W d with
  | zero =>
    simp only [↓reduceIte,result,eq,zero_pow (by decide : 2 ≠ 0),zero_mul,Option.map_none]
    exact (Within.one (f:=step F) (x:=.count (.done n (Pack.mem A d (Select.precision n b 0)) 0)) rfl).mono (Nat.le_add_left _ _)
  | succ k =>
    have p := positive h hn hf hs
    rw [eq] at p
    simp only [Nat.succ_ne_zero,↓reduceIte]
    exact .cons rfl p
end GraphRegularity.Gate.Trial.Partition.Linear
