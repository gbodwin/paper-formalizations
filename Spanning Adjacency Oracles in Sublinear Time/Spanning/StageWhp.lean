import Spanning.StageQuality

namespace Spanning.Stage
open Multi Scan GeneralRead Finset
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {d s r : K}

theorem theorem_4_5 (I : Input n) (hn : 2 ≤ n)
    (sp : 0 ≤ s) (root : s^2 = d) (avg : (volume I.graph:K) = n*d) (rp : 1 ≤ r) :
    let L := (Nat.clog 2 n:K)
    let δ := (cutoff I hn .three:K)
    rare (n^92) (Joint I hn .three ⌈r⌉₊ d s (2*r) fun H =>
      Spanner I.graph H 3 ∧
        (H.card:K) ≤ 4*(n:K)^2/δ+(L+1)*(2001*(n:K)^2*L/δ+1000*(n:K)^2*L/r)) := by
  intro L δ
  refine consequence I hn .three ⌈r⌉₊ sp root avg (round_cost rp) _ ?_
  exact fun _ h => degree_three (zero_lt_one.trans_le rp) h

theorem theorem_5_7 (I : Input n) (hn : 2 ≤ n)
    (sp : 0 ≤ s) (root : s^2 = d) (avg : (volume I.graph:K) = n*d) (rp : 1 ≤ r) :
    let L := (Nat.clog 2 n:K)
    let δ := (cutoff I hn .five:K)
    rare (n^92) (Joint I hn .five ⌈r⌉₊ d s (2*r) fun H =>
      Spanner I.graph H 5 ∧ (H.card:K) ≤ 4*(n:K)^2/δ^2+
        (L+1)*(n+4000000*(n:K)^2*L^2/δ^2+2000000*(n:K)^2*L^2/(r*δ))) := by
  intro L δ
  refine consequence I hn .five ⌈r⌉₊ sp root avg (round_cost rp) _ ?_
  exact fun _ h => degree_five (zero_lt_one.trans_le rp) h

end Spanning.Stage
