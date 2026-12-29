import GreedyShortcuts.ChainDistanceDP

/-! Boolean reachability from the supplied original adjacency. A simple
shortest path makes the n-horizon cap complete even in cyclic digraphs. -/
namespace GreedyShortcuts.FiniteReachabilityDP
open SimpleGraph DirectedPaths FiniteDistanceDP CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking
variable {n : ℕ}

def reaches (edge : Fin n → Fin n → Bool) (s t : Fin n) : Bool :=
  decide (value edge (fun _ _ => 1) (n+1) t n s < n+1)

@[simp] theorem unit_walkCost {s t : Fin n} (p : DWalk s t) :
    walkCost (fun _ _ => 1) p=p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih,Nat.add_comm]

/-- The unit-weight rows compute exact hop distance on each reachable pair,
including on cyclic input. -/
theorem value_eq_hopDist (G : Fin n → Fin n → Prop)
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ G u v)
    {s t : Fin n} (hr : Reachable G s t) :
    value edge (fun _ _ => 1) (n+1) t n s = hopDist G s t := by
  have hd : hopDist G s t < n := by
    simpa only [Fintype.card_fin] using hopDist_lt_card G hr
  have hp := canonical_optimal G s t hr
  have hpb := allowed_mono (fun u v h => (he u v).mpr h) hp.1
  have hl : (canonical G s t hr).length ≤ n := (hopDist_eq G hr ▸ hd).le
  have hle := value_le_walk edge (fun _ _ => 1) (n+1) t n (canonical G s t hr) hpb hl
  rw [unit_walkCost, ← hopDist_eq G hr] at hle
  obtain ⟨q,hq,_,hcost⟩ := value_sound edge (fun _ _ => 1) (n+1) t n s (by omega)
  have hq' := hopDist_le_walk G q (allowed_mono (fun u v h => (he u v).mp h) hq)
  rw [unit_walkCost] at hcost
  omega

theorem reaches_iff_reachable (G : Fin n → Fin n → Prop)
    (edge : Fin n → Fin n → Bool) (he : ∀u v,edge u v=true ↔ G u v)
    (s t : Fin n) : reaches edge s t=true ↔ Reachable G s t := by
  simp only [reaches,decide_eq_true_eq]
  constructor
  · intro hv
    obtain ⟨p,hp,_,_⟩ := value_sound edge (fun _ _ => 1) (n+1) t n s hv
    exact ⟨p,allowed_mono (fun u v h => (he u v).mp h) hp⟩
  · intro hr
    rw [value_eq_hopDist G edge he hr]
    have hd : hopDist G s t < n := by simpa only [Fintype.card_fin] using hopDist_lt_card G hr
    exact Nat.lt_succ_of_lt hd

theorem reaches_iff (G : Fin n → Fin n → Prop) (_hG : Acyclic G)
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ G u v)
    (s t : Fin n) : reaches edge s t = true ↔ Reachable G s t :=
  reaches_iff_reachable G edge he s t

/-- Compute one unit-distance row per target and share it across all sources. -/
def hopTable (edge : Fin n → Fin n → Bool) : Vector (Vector ℕ n) n :=
  Vector.ofFn fun t => rows edge (fun _ _ => 1) (n+1) t n

theorem hopTable_value (edge : Fin n → Fin n → Bool) (s t : Fin n) :
    (hopTable edge)[t][s] = value edge (fun _ _ => 1) (n+1) t n s := by
  simp [hopTable, value]

theorem hopTable_reachable (edge : Fin n → Fin n → Bool) (s t : Fin n) :
    (hopTable edge)[t][s] < n+1 ↔ Reachable (fun u v => edge u v = true) s t := by
  rw [hopTable_value edge s t]
  simpa only [reaches, decide_eq_true_eq] using
    reaches_iff_reachable (fun u v => edge u v = true) edge (fun _ _ => Iff.rfl) s t

theorem hopTable_hopDist (edge : Fin n → Fin n → Bool) {s t : Fin n}
    (hr : Reachable (fun u v => edge u v = true) s t) :
    (hopTable edge)[t][s] = hopDist (fun u v => edge u v = true) s t :=
  (hopTable_value edge s t).trans (value_eq_hopDist _ edge (fun _ _ => Iff.rfl) hr)

def table (edge : Fin n → Fin n → Bool) : Vector (Vector Bool n) n :=
  let distances := hopTable edge
  Vector.ofFn fun t =>
    let row := distances[t]
    Vector.ofFn fun s => decide (row[s] < n+1)

theorem table_reaches (edge : Fin n → Fin n → Bool) (s t : Fin n) :
    (table edge)[t][s] = reaches edge s t := by
  simp [table, hopTable, reaches, value]

/-- The original transitive closure, without diagonal pairs, in vertex order. -/
def closureEdges (edge : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  let reachable := table edge
  ((List.finRange n).flatMap (fun s => (List.finRange n).map (fun t => (s,t)))).filter
    (fun st => decide (st.1 ≠ st.2) && reachable[st.2][st.1])

theorem closureEdges_iff (G : Fin n → Fin n → Prop) (edge : Fin n → Fin n → Bool)
    (he : ∀ u v, edge u v = true ↔ G u v) (e : Fin n × Fin n) :
    e ∈ closureEdges edge ↔ e ∈ candidates G := by
  rcases e with ⟨s,t⟩
  simp [closureEdges, mem_candidates]
  intro _
  change (table edge)[t][s] = true ↔ Reachable G s t
  rw [table_reaches edge s t, reaches_iff_reachable G edge he s t]

end GreedyShortcuts.FiniteReachabilityDP
