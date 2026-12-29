import Spanning.LevelPhysical
import Spanning.LevelClock

namespace Spanning.Levels
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n k : ℕ} {ρ r : K}

/-- The deterministic phase is charged from already generated ordered
sample lists and independent marks. Sampling time is separate. -/
def Prepared (I : Input n) (r ρ : K) (j : ℕ) (a : Tape n k) :=
  ∀ u : Requests n,
    let q := material (plan I a) u
    let H := I.graph.filter fun e => lookup (plan I a) e
    (q.steps:K) ≤ deterministicLimit I k j ρ ∧ Serves I q.val H ∧
    Spanner I.graph H (2*(k+1)-1) ∧ (H.card:K) ≤ n*((k:K)+1+(48+24*j)*r*ρ^2)

theorem prepared_whp (I : Input n) (hn : 2 ≤ n) (le : k+1 ≤ n)
    (h : 1 ≤ r) (e : r^(k+1) = n) (hp : 1 ≤ ρ) :
    let j := Nat.clog 2 n*100
    (paper (selection h) I k ρ j).prob (fun a => ¬Prepared I r ρ j a) ≤ 1/(n:K)^95 := by
  intro j
  apply le_trans _ (paper_size I hn le h e hp)
  apply Law.support_mono
  intro a m bad
  by_contra ok
  apply bad
  intro u
  exact ⟨material_time hn hp m u,(material_ok (plan I a) u).serves le,ok⟩

end Spanning.Levels
