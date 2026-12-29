import SweepBound
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths Pre
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k r : ℕ}

/-- Obligations for the last augment. The old flow need not have a
particular path decomposition. The bank-8 labels are not assumed dual. -/
structure LastPass (c : Config) (k r : ℕ) where
  old : Flow (graph c) k r
  smaller : r < k
  optimal : old.IsMinCost
  labels : ℕ → Node c → ℕ
  sweeps : Sweeps old.residual (Flow.residualPrice (graph c)) (dim c) .source labels
  finalLabels : ∀ x, labels (dim c-1) x = labelAt c x
  changed : ∀ x y, old.amount x y ≠ amtAt c x y →
    labelAt c x = labelAt c y + gainAt c x y

theorem last_prices (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c))
    (count : slots c = k) (pass : LastPass c k r) : Reduced c (amtAt c) := by
  have ineq := pass.sweeps.constraints
    (fun x y e => (unit_cost ac (f:=pass.old) x y e).2)
    (cycles ac pass.optimal) (connected ac pass.old pass.smaller) (pass.old.residual_irreflexive ac)
  have cert := pass.old.priceCertificate_of_residual_constraints ac _ ineq
  apply last_tight _ pass.changed
  intro x y
  have t := cert x y
  simp only [Flow.reducedCost,pass.finalLabels,cost_exact ok hn] at t
  rw [cap_exact ok hn,count]
  constructor
  · intro h
    have := t.1 h
    omega
  · intro h
    have := t.2 h
    omega

/-- A projected extraction trace. The RAM increments bank 11 once per
mark and records the original label in bank 12 in visitation order. -/
structure ExtractionTrace (c : Config) (k : ℕ) where
  units : Fin k → UnitPath (Fin c.n)
  legal : ∀ d, Allowed (ChainCoverFlow.edge (graph c)) (units d)
  spent : ∀ v, amtAt c (Vertex.entry v) (Vertex.mark v) =
    ∑ d, ChainCoverFlow.traverse (units d) (Vertex.entry v) (Vertex.mark v)
  lengths : ∀ d : Fin k, size c d.val = (marks (units d)).length
  list : ∀ d : Fin k, ∀ j : Fin (marks (units d)).length,
    item c d.val j.val = ((marks (units d)).get j).val

def decoded (ok : Valid c) (hn : 8 ≤ c.n) (h : Feasible c k) (t : ExtractionTrace c k) :
    Rows (h.flow ok hn) := ⟨t.units,t.legal,by simp only [Feasible.flow]; exact t.spent⟩

theorem machine (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c))
    (h : Feasible c k) (pass : LastPass c k r) (t : ExtractionTrace c k) (q : EmitsBank c) :
    let J := supply c (passes c)
    (run c.n c.input).2 ≤ 20*c.input.size+2^147*c.n^5 ∧
    (∀ a b : Fin c.n, printed c a.val b.val ↔ (a,b) ∈ J) ∧
    J ⊆ candidates (graph c) ∧ J.card ≤ Queue.rate c.n*c.n+2^130*c.n+2 ∧
    ((decoded ok hn h t).context ac).stopped (Nat.nthRoot 3 c.n) J ∧
    (∀ s t, Reachable (DirectedPaths.augment (graph c) J) s t ↔ Reachable (graph c) s t) ∧
    ∀ s t, Reachable (graph c) s t →
      hopDist (DirectedPaths.augment (graph c) J) s t ≤ 7*Nat.nthRoot 3 c.n+4 := by
  have pos : 0 < k := h.width ▸ (width_bound ok hn).1
  exact output ac (decoded ok hn h t) ok hn pos _
    (h.prices ok hn (last_prices ok hn ac h.width pass))
    ⟨h.width,by simp only [decoded];exact t.lengths,by simp only [decoded];exact t.list⟩ q
end ShortcutRAM.Dense
