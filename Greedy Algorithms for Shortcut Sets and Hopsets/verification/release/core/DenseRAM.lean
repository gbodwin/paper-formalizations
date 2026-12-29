import QueueRAM
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints Pre Cache E Cmd
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k i : ℕ} {f : Flow (graph c) k i} {m t u : Mem} {x y : Node c}

/-- The exact boundary between the physical preprocessor and the original greedy loop. -/
theorem cover_state (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c))
    (w : slots c = k) :
    EmitsBank c ∧ QueueRefines c ∧ ∃ T : ChainDistance.Context (Fin c.n) (Fin k),
      Packed c T ∧ Pre.Layout c T (start c) ∅ ∧ T.K = Queue.rate c.n ∧
      ChainCover.IsCover T (c.n/k) := by
  obtain ⟨h,price⟩ := flow_checks ok hn ac w
  obtain ⟨trace⟩ := real_trace ok hn ac h
  let R := decoded ok hn h trace
  have writes : Writes R := ⟨w,trace.lengths,trace.list⟩
  have pack := packed_rows ac R writes
  have range := pack.ranges ok hn
  have q := queues range
  have bank := all_rows range q
  let T := R.context ac
  have cover := R.covers ac (w ▸ (width_bound ok hn).1) _ (h.prices ok hn price)
  rw [Fintype.card_fin] at cover
  exact ⟨bank,q,T,pack,pack.layout ok hn
    (label_agreement (space c) range T.chains T.disjoint w pack.lens pack.items)
    (emitted ac R writes bank),congrArg Queue.rate (Fintype.card_fin _),cover⟩

theorem raw_cover (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) :
    let width := Nat.nthRoot 3 (8*c.n^2)
    Feasible c width ∧ Reduced c (amtAt c) ∧ EmitsBank c ∧ QueueRefines c ∧
    ∃ T : ChainDistance.Context (Fin c.n) (Fin width),
      Packed c T ∧ Pre.Layout c T (start c) ∅ ∧ T.K = Queue.rate c.n ∧
      ChainCover.IsCover T (c.n/width) := by
  have w : slots c = Nat.nthRoot 3 (8*c.n^2) := exact_width ok hn
  exact ⟨(flow_checks ok hn ac w).1,(flow_checks ok hn ac w).2,cover_state ok hn ac w⟩

/-- No flow, price, chain, layout, emission, or solver assumptions. -/
theorem dense_ram (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) :
    let J := supply c (passes c)
    (run c.n c.input).2 ≤ 20*c.input.size+2^147*c.n^5 ∧
    (∀ a b : Fin c.n, printed c a.val b.val ↔ (a,b) ∈ J) ∧
    J ⊆ candidates (graph c) ∧ J.card ≤ Queue.rate c.n*c.n+2^130*c.n+2 ∧
    (∀ s t, Reachable (DirectedPaths.augment (graph c) J) s t ↔ Reachable (graph c) s t) ∧
    ∀ s t, Reachable (graph c) s t →
      hopDist (DirectedPaths.augment (graph c) J) s t ≤ 7*Nat.nthRoot 3 c.n+4 := by
  obtain ⟨h,p,_,q,_⟩ := raw_cover ok hn ac
  exact from_checks ok hn ac h p q
end ShortcutRAM.Dense
