import Spanning.TradeBits
import Spanning.ScreenCost

namespace Spanning.Stage
open Multi Scan GeneralRead
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {D s b r : K}

def Outcome (m : Mode) (I : Input n) (time edges : K)
    (q : Memory.CPU.Task (Option (Code n))) :=
  (q.steps:K) ≤ time ∧ ∃ H, Checks m I q.val H ∧ Spanner I.graph H m.stretch ∧
    (H.card:K) ≤ edges

/-- A parameter-selected constant oracle. No input probes or random bits. -/
def allYes (n : ℕ) : Memory.CPU.Task (Option (Code n)) := ⟨none,0⟩

omit [IsStrictOrderedRing K] in
theorem whole (I : Input n) (m : Mode) {time edges : K} (t : 0 ≤ time)
    (e : (I.graph.card:K) ≤ edges) : Outcome m I time edges (allYes n) := by
  refine ⟨by simpa [allYes] using t,I.graph,verified _ _ _ _ (by simp [allYes]) ?_,?_,e⟩
  · intro u w
    change (I.adj u w && true) = true ↔ _
    simp [Input.adj]
  · apply spanner_of_edges (fun _ a => a)
    exact fun _ h => (Short.edge h).relax (by cases m <;> decide)

theorem raw_nonneg (n w : ℕ) (dp : 0 ≤ D) (sp : 0 ≤ s) (rp : 0 < r) (bp : 0 < b) :
    0 ≤ (n*min (D/b) s+n*r)*(w:K) := by
  have u : 0 ≤ min (D/b) s := le_min (div_nonneg dp bp.le) sp
  exact mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) u)
    (mul_nonneg (Nat.cast_nonneg _) rp.le)) (Nat.cast_nonneg _)

variable [FloorSemiring K]

/-- The original 4.5 bounds for every positive real parameter. Below
one, specialize at parameter selection time to the constant oracle. -/
theorem positive_three (I : Input n) (hn : 2 ≤ n) (sp : 0 ≤ s) (root : s^2 = D)
    (avg : (volume I.graph:K) = n*D) (rp : 0 < r) (bp : 1 ≤ b) (be : b^2 = n) :
    let δ := realCut I hn b
    let time := (n*min (D/δ) s+n*r)*(2*multiplier (Nat.clog 2 n):ℕ)
    let size := threeFactor n*((n:K)^2/δ+(n:K)^2/r)
    if 1 ≤ r then
      (∃ k : ℕ, Fintype.card (Seeds I .three ⌈r⌉₊) = 2^k ∧ (k:K) ≤ time) ∧
      rare (n^92) (fun z : Seeds I .three ⌈r⌉₊ =>
        Outcome .three I time size (loop I hn .three ⌈r⌉₊ z))
    else Outcome .three I time size (allYes n) := by
  intro δ time size
  split
  · rename_i a
    exact ⟨bits_trade I hn .three sp root avg a bp be,
      trade_three I hn sp root avg a bp be⟩
  · rename_i a
    have p : 0 < δ := (zero_lt_one.trans_le bp).trans_le (le_max_left ..)
    apply whole I .three (raw_nonneg _ _ (root ▸ sq_nonneg s) sp rp p)
    exact (Screen.input_cap I).trans (Screen.three_size _ _ rp (le_of_not_ge a) p
      (by unfold threeFactor;omega))

end Spanning.Stage
