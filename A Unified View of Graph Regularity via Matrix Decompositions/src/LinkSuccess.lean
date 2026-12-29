import LinkConvert
import LinkClean
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
def result [NeZero n] (m b : Bool) (g : Fin n → Fin n → Bool) (R : Option (Machine.Record n)) :=
  (TableRun.execute 0 (Key.vs n) (graphQ g) (halves m n) b (R.map Machine.data)).1
def success (m b : Bool) := convert ▷▷ route m b ▷▷ clean
def successCost (n w r : ℕ) :=
  let D := divisions n r
  let B := room w D
  Box.join (convertCost n w r) (Box.join (routeCost n r B D) (cleanCost n r B))
theorem successT [NeZero n] (hw : 0 < w) (g : Fin n → Fin n → Bool)
    (R : Machine.Record n) (hv : Legal n w R.weights) (j : ℕ) (τ : ℚ) (m b : Bool) :
    (success m b).Runs (successCost n w R.len) (win w j τ (graphQ g) R)
      (answer m g (result m b g (some R))) := by
  let d := divisions n R.len
  let B := room w d
  let T := Key.Finish.victor m b g (TableRun.build R.weights R.t.mask d (Balanced.tree n)).1
  have eq : result m b g (some R) = T := by
    rw [result,Option.map_some,TableRun.execute,←show Balanced.tree n = TableRun.make 0 (Key.vs n) by rfl,height]
    rfl
  rw [eq]
  exact (convertT hw g R hv j τ).seqT ((routeT R.t.mask m b (input hv d) g).seqT
    (cleanT R.weights R.t.mask B d (answer m g T)))
end GraphRegularity.Gate.Trial.Handoff
