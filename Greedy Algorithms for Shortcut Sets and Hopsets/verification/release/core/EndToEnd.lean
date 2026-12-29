import Deplete
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow DirectedPaths Pre CanonicalSegments Cache
variable {c : Config} {k r : ℕ}

theorem real_trace (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (h : Feasible c k) :
    Nonempty (ExtractionTrace c k) := by
  obtain ⟨r,f,P,s⟩ := drained ok hn ac h
  have z : r = 0 := by have := s.total;omega
  subst r
  have stored (i : Fin k) : Stored c (start c) i.val (marks (P i)) := by
    rw [start_four]
    apply (s.saved i).frame
    intro b hb j
    rw [frame _ post _ (by rcases hb with rfl|rfl|rfl <;> decide +kernel),
      frame _ fourHop _ (by rcases hb with rfl|rfl|rfl <;> decide +kernel)]
  refine ⟨⟨P,s.legal,?_,fun i => (stored i).1,fun i j => (stored i).2 j.val j.isLt⟩⟩
  intro v
  rw [s.count,f.zero_flow_amount ac,zero_add]

theorem from_checks (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c))
    (h : Feasible c k) (price : Reduced c (amtAt c)) (q : QueueRefines c) :
    let J := supply c (passes c)
    (run c.n c.input).2 ≤ 20*c.input.size+2^147*c.n^5 ∧
    (∀ a b : Fin c.n, printed c a.val b.val ↔ (a,b) ∈ J) ∧
    J ⊆ candidates (graph c) ∧ J.card ≤ Queue.rate c.n*c.n+2^130*c.n+2 ∧
    (∀ s t, Reachable (DirectedPaths.augment (graph c) J) s t ↔ Reachable (graph c) s t) ∧
    ∀ s t, Reachable (graph c) s t →
      hopDist (DirectedPaths.augment (graph c) J) s t ≤ 7*Nat.nthRoot 3 c.n+4 := by
  obtain ⟨t⟩ := real_trace ok hn ac h
  have w : Writes (decoded ok hn h t) :=
    ⟨h.width,by simp only [decoded];exact t.lengths,by simp only [decoded];exact t.list⟩
  have p := packed_rows ac _ w
  obtain ⟨work,em,leg,bound,_,reach,hop⟩ := output ac (decoded ok hn h t)
    ok hn (h.width ▸ (width_bound ok hn).1) _ (h.prices ok hn price) w (all_rows (p.ranges ok hn) q)
  exact ⟨work,em,leg,bound,reach,hop⟩

theorem from_banks (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c))
    (h : Feasible c k) (pass : LastPass c k r) (q : QueueRefines c) :
    let J := supply c (passes c)
    (run c.n c.input).2 ≤ 20*c.input.size+2^147*c.n^5 ∧
    (∀ a b : Fin c.n, printed c a.val b.val ↔ (a,b) ∈ J) ∧
    J ⊆ candidates (graph c) ∧ J.card ≤ Queue.rate c.n*c.n+2^130*c.n+2 ∧
    (∀ s t, Reachable (DirectedPaths.augment (graph c) J) s t ↔ Reachable (graph c) s t) ∧
    ∀ s t, Reachable (graph c) s t →
      hopDist (DirectedPaths.augment (graph c) J) s t ≤ 7*Nat.nthRoot 3 c.n+4 := by
  exact from_checks ok hn ac h (last_prices ok hn ac h.width pass) q
end ShortcutRAM.Dense
