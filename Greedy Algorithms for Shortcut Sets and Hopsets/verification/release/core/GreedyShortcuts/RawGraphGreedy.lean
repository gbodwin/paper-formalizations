import GreedyShortcuts.ExecutableTraceBounds
import GreedyShortcuts.FiniteReachabilityDP
import GreedyShortcuts.GraphGreedy

/-! Unweighted Algorithm 1 from Boolean adjacency. Distances are computed
once per target for each score, and ties use the order of the original closure. -/
namespace GreedyShortcuts.RawGraphGreedy

open DirectedPaths FiniteExecutableGreedy FiniteReachabilityDP

variable {n : ℕ}

abbrev Graph (edge : Fin n → Fin n → Bool) (u v : Fin n) : Prop := edge u v = true

def score (edge : Fin n → Fin n → Bool) (β : ℕ)
    (demands H : Finset (Fin n × Fin n)) : ℕ :=
  let distances := hopTable (fun u v => edge u v || decide ((u,v) ∈ H))
  ∑ e ∈ demands, GraphGreedy.contribution β distances[e.2][e.1]

theorem score_eq_potential (edge : Fin n → Fin n → Bool) (β : ℕ)
    (H : Finset (Fin n × Fin n)) :
    score edge β (closureEdges edge).toFinset H = GraphGreedy.potential (Graph edge) β H := by
  have hC : (closureEdges edge).toFinset = candidates (Graph edge) := by
    ext e
    simp [closureEdges_iff (Graph edge) edge (fun _ _ => Iff.rfl)]
  unfold score GraphGreedy.potential
  rw [hC]
  apply Finset.sum_congr rfl
  intro e he
  rw [hopTable_value _ e.1 e.2, value_eq_hopDist (augment (Graph edge) H) _
    (fun u v => by simp [Graph, augment])
    (reachable_augment _ _ ((mem_candidates _ _).mp he).2)]

def trace (edge : Fin n → Fin n → Bool) (β k : ℕ) : Finset (Fin n × Fin n) :=
  let choices := closureEdges edge
  let potential := score edge β choices.toFinset
  run choices potential (fun H => decide (potential H = 0)) k

@[simp] theorem trace_zero (edge : Fin n → Fin n → Bool) (β : ℕ) :
    trace edge β 0 = ∅ := rfl

def output (edge : Fin n → Fin n → Bool) (β : ℕ) : Finset (Fin n × Fin n) :=
  let choices := closureEdges edge
  let demands := choices.toFinset
  let potential := score edge β demands
  runUntil choices potential (fun H => decide (potential H = 0)) demands.card ∅

theorem output_eq_trace (edge : Fin n → Fin n → Bool) (β : ℕ) :
    output edge β = trace edge β (closureEdges edge).toFinset.card :=
  runUntil_eq_run _ _ _ _

private noncomputable def system (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) :
    FiniteThresholdGreedy.System (Fin n × Fin n) :=
  (GraphGreedy.system (Graph edge) β hβ).toThreshold (GraphGreedy.potential_antitone (Graph edge) β)

private theorem represents (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) :
    Represents (system edge β hβ) (closureEdges edge) (score edge β (closureEdges edge).toFinset)
      (fun H => decide (score edge β (closureEdges edge).toFinset H = 0)) where
  choices_iff := closureEdges_iff (Graph edge) edge (fun _ _ => Iff.rfl)
  score_eq := fun H _ => score_eq_potential edge β H
  stopped_iff H _ := by
    change (decide (score edge β (closureEdges edge).toFinset H = 0) = true) ↔
      GraphGreedy.potential (Graph edge) β H = 0
    simp [score_eq_potential]

theorem trace_legal (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) (k : ℕ) :
    trace edge β k ⊆ candidates (Graph edge) :=
  (represents edge β hβ).run_legal k

/-- Every active transition adds one fresh edge maximizing the actual raw drop. -/
theorem trace_step (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) (k : ℕ)
    (hpos : 0 < GraphGreedy.potential (Graph edge) β (trace edge β k)) :
    let H := trace edge β k
    let P := GraphGreedy.potential (Graph edge) β
    ∃ e ∈ candidates (Graph edge), e ∉ H ∧ trace edge β (k+1) = insert e H ∧
      ∀ f ∈ candidates (Graph edge), P H - P (insert f H) ≤ P H - P (insert e H) := by
  let H := trace edge β k
  let P := GraphGreedy.potential (Graph edge) β
  have hs : ¬(system edge β hβ).stopped H := Nat.ne_of_gt hpos
  obtain ⟨e,he,hstep,hm⟩ := (represents edge β hβ).step_minimizes H (trace_legal edge β hβ k) hs
  obtain ⟨f,hf,hprogress⟩ := GraphGreedy.potential_progress (Graph edge) β hβ H hpos
  have he' : e ∉ H := by
    intro hel
    have hlt : P (insert e H) < P H := (hm f hf).trans_lt hprogress
    rw [Finset.insert_eq_of_mem hel] at hlt
    exact (Nat.lt_irrefl _) hlt
  exact ⟨e,he,he',hstep,fun f hf => Nat.sub_le_sub_left (hm f hf) _⟩

theorem trace_stable (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) {k : ℕ}
    (hz : GraphGreedy.potential (Graph edge) β (trace edge β k) = 0) (j : ℕ) :
    trace edge β (k+j) = trace edge β k :=
  (represents edge β hβ).run_stable k hz j

theorem output_legal (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) :
    output edge β ⊆ candidates (Graph edge) := by
  rw [output_eq_trace]
  exact trace_legal edge β hβ _

theorem output_zero (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) :
    GraphGreedy.potential (Graph edge) β (output edge β) = 0 := by
  rw [output_eq_trace]
  exact (represents edge β hβ).run_terminates

theorem output_hop_bound (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β)
    {s t : Fin n} (hs : Reachable (Graph edge) s t) :
    hopDist (augment (Graph edge) (output edge β)) s t ≤ β :=
  GraphGreedy.hop_bound_of_zero _ _ _ (output_zero edge β hβ) hs

theorem output_reachable_iff (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) (s t : Fin n) :
    Reachable (augment (Graph edge) (output edge β)) s t ↔ Reachable (Graph edge) s t :=
  reachable_augment_iff _ _ (output_legal edge β hβ) s t

theorem output_card_le (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) :
    (output edge β).card ≤ n ^ 2 := by
  simpa only [Fintype.card_fin] using
    (Finset.card_le_card (output_legal edge β hβ)).trans (GraphGreedy.candidates_card_le (Graph edge))

theorem output_empty_of_le_target (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) (hn : n ≤ β) :
    output edge β = ∅ := by
  have hz : GraphGreedy.potential (Graph edge) β (trace edge β 0) = 0 :=
    GraphGreedy.potential_zero_of_card_le _ _ (by simpa only [Fintype.card_fin] using hn) _
  rw [output_eq_trace]
  simpa only [Nat.zero_add, trace_zero] using trace_stable edge β hβ hz (closureEdges edge).toFinset.card

/-- A witness at each legal active state is enough to bound this exact run. -/
theorem output_card_of_relative_progress (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β)
    (D k : ℕ) (hD : 0 < D)
    (hrate : ∀ H ⊆ candidates (Graph edge), 0 < GraphGreedy.potential (Graph edge) β H →
      ∃ e ∈ candidates (Graph edge), GraphGreedy.potential (Graph edge) β H ≤ D *
        (GraphGreedy.potential (Graph edge) β H - GraphGreedy.potential (Graph edge) β (insert e H)))
    (hsmall : n ^ 3 < 2 ^ k) : (output edge β).card ≤ k*D := by
  rw [output_eq_trace]
  apply (represents edge β hβ).final_card_of_relative_progress D k hD (fun _ => Iff.rfl)
  · exact fun S hs => hrate S.1 S.2 (Nat.pos_of_ne_zero hs)
  · have hc : GraphGreedy.potential (Graph edge) β ∅ ≤ n^3 := by
      simpa only [Fintype.card_fin] using GraphGreedy.potential_le_cube (Graph edge) β ∅
    exact hc.trans_lt hsmall

end GreedyShortcuts.RawGraphGreedy
