import PartCore
import PartLinear1
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
variable {F : Solver}
def solve (F : Solver) := introData ▷▷ prepare ▷▷ core (link F)
def complete (n b D s U : ℕ) :=
  let w := Select.precision n b D
  Box.join (Linear.readTime n D) (Box.join (time n b D) (price n b s D (tariff n w s U)))
theorem solveT (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p)
    (hf : Accept F L A d (Select.precision n b (W d)) s U)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s) :
    (solve F).Runs (complete n b (W d) s U)
      (data b A d) (out b A d (PositiveSelector.select (LP.adapter (asLP L)) A d)) :=
  (introDataT b A d).seqT ((prepareT b A d).seqT (coreT h hn (linkT hf) hs))
def size (n b D a : ℕ) := (n+b+D+2)^a
open Growth in
theorem polynomial (a u : ℕ) :
    ∃ j : ℕ, ∀ n b D, complete n b D (size n b D a) (size n b D u) ≤ size n b D j := by
  have e (k : ℕ) : Poly (fun p => Linear.size p.1 p.2.1 p.2.2 k) := ⟨k,fun _ => le_rfl⟩
  have w := g_Select_precision first second third
  have t := g_Trial_Partition_Linear_tariff first w (e a) (e u)
  have x := g_Trial_Partition_Linear_totalTime first second (e a) third t
  have y := Growth.add (g_Compact_charge first (Growth.add first (constant 2)) w) x
  have z := g_Trial_Box_join planG.2 (g_Trial_Box_join second third)
  have v := Growth.add third (constant 1)
  have k := Growth.add v (constant 1)
  have j := Growth.add v (Growth.add (Growth.add (Growth.mul v k) (constant 1)) (Growth.add k (constant 1)))
  have r := Growth.add (Growth.mul first j) (Growth.add (Growth.add (Growth.mul first k) (constant 1)) (constant 1))
  obtain ⟨m,h⟩ := g_Trial_Box_join r (g_Trial_Box_join z y)
  exact ⟨m,fun n b D => h (n,b,D)⟩
end GraphRegularity.Gate.Trial.Partition.Linear
