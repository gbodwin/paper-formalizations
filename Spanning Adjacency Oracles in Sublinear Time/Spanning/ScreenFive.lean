import Spanning.ScreenJoint

namespace Spanning.Stage
open Multi Scan GeneralRead
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {D s b r : K}

/-- Positive-parameter 5.7. The outer choice depends only on n and r.
The screen threshold uses the supplied cube root of n, never D or δ. -/
theorem positive_five (I : Input n) (hn : 2 ≤ n) (sp : 0 ≤ s) (root : s^2 = D)
    (avg : (volume I.graph:K) = n*D) (rp : 0 < r) (bp : 1 ≤ b) (be : b^3 = n) :
    let δ := realCut I hn b
    let u := min (D/δ) s
    let time := (n*u+n*r)*(unitCost n:K)
    if 1 ≤ r then
      (∃ k : ℕ, Fintype.card (Seeds I .five ⌈r⌉₊) = 2^k ∧ (k:K) ≤ time) ∧
      rare (n^92) (fun z : Seeds I .five ⌈r⌉₊ =>
        Outcome .five I time (sizeFive n δ r) (loop I hn .five ⌈r⌉₊ z))
    else if (n:K)*r ≤ 1 then
      Outcome .five I time (sizeFive n δ r) (allYes n)
    else Screened I hn δ u r (max b (1/r)) := by
  intro δ u time
  split
  · rename_i a
    exact ⟨bits_trade I hn .five sp root avg a bp be,trade_five I hn sp root avg a bp be⟩
  · rename_i a
    split
    · rename_i nr
      have p : 0 < δ := (zero_lt_one.trans_le bp).trans_le (le_max_left ..)
      have c : δ ≤ n := max_le (Screen.cube_gap bp be).1 (Nat.cast_le.mpr (Screen.min_cap I hn))
      apply whole I .five (raw_nonneg _ _ (root ▸ sq_nonneg s) sp rp p)
      exact (Screen.whole_small I rp p c nr).trans
        (Screen.input_size _ _ rp p (by unfold fiveFactor;omega))
    · rename_i nr
      exact screened I hn sp root avg rp (le_of_not_ge a) (le_of_not_ge nr) bp be

end Spanning.Stage
