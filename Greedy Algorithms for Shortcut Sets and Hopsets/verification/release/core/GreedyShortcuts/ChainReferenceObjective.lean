import GreedyShortcuts.ChainComputedReference
import GreedyShortcuts.ChainReferenceGreedy
import GreedyShortcuts.ChainExecutableObjective

/-! Executable normalized distance and objective for the fixed-reference rule.
The reference table depends only on the input, before any greedy insertions. -/
namespace GreedyShortcuts.ChainReferenceObjective

open Finset SimpleGraph DirectedPaths ChainFirst ChainFixedReference ChainTransitionCost FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking

variable {n m : ℕ} (T : ChainDistance.Context (Fin n) (Fin m))
variable (edge : Fin n → Fin n → Bool)

abbrev ReferenceTable (n : ℕ) := Vector (Vector (Finset (Fin n)) n) n

def referenceTable : ReferenceTable n :=
  Vector.ofFn fun s => Vector.ofFn fun t => (ChainComputedReference.referenceVertices T edge s t).toFinset

structure FrozenInput (n m : ℕ) where
  references : ReferenceTable n
  colors : Vector (Option (Fin m)) n
  entry : Vector (Vector Bool n) n
  base : Finset (Fin n × Fin n)

/-- Materialize the parts of the source filter shared by all candidate states. -/
def freeze : FrozenInput n m where
  references := referenceTable T edge
  colors := Vector.ofFn (ChainComputedFilter.color T)
  entry := Vector.ofFn fun s => Vector.ofFn fun v => decide (ChainComputedFilter.first T edge s v = v)
  base := T.base

private theorem table_mem (he : ∀ u v, edge u v = true ↔ T.G u v)
    {s t : Fin n} (hr : Reachable T.G s t) (v : Fin n) :
    v ∈ (referenceTable T edge)[s.val][t.val] ↔
      v ∈ (reference T (ChainComputedReference.priorities T) s t hr).support := by
  simp [referenceTable, ChainComputedReference.referenceVertices_eq T edge he hr]

/-- The source filter enforces early entry. Restrict its heads to the frozen
reference vertices, with the starting vertex already on the reference. -/
private def restricted (C : FrozenInput n m) (S : Finset (Fin n))
    (H : Finset (Fin n × Fin n)) (s u v : Fin n) : Bool :=
  (edge u v || decide ((u,v) ∈ C.base) || decide ((u,v) ∈ H)) &&
    (decide (C.colors[u.val] = C.colors[v.val]) || decide (C.colors[v.val] = none) || C.entry[s.val][v.val]) &&
    decide (v ∈ S)

private theorem restricted_iff (he : ∀ u v, edge u v = true ↔ T.G u v)
    (S : Finset (Fin n)) (H : Finset (Fin n × Fin n)) (s u v : Fin n) :
    restricted edge (freeze T edge) S H s u v = true ↔ T.graph H s u v ∧ v ∈ S := by
  simp only [restricted, freeze, Vector.getElem_ofFn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    ChainComputedFilter.color_eq_label, ChainComputedFilter.first_eq T edge he, he,
    ChainDistance.Context.graph, NormalizedReachability.filtered, augment, Finset.mem_union]
  tauto

private theorem allowed_heads {G : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    {s t : Fin n} (p : DWalk s t) (hs : s ∈ S) :
    Allowed (fun u v => G u v ∧ v ∈ S) p ↔ Allowed G p ∧ ∀ v ∈ p.support, v ∈ S := by
  induction p with
  | nil => simp [allowed_nil, hs]
  | @cons s u t h p ih =>
    simp only [allowed_cons, Walk.support_cons]
    constructor
    · rintro ⟨⟨hG, hu⟩, hp⟩
      obtain ⟨hpG, hpS⟩ := (ih hu).mp hp
      exact ⟨⟨hG, hpG⟩, fun v hv => (List.mem_cons.mp hv).elim (fun he => he.symm ▸ hs) (hpS v)⟩
    · rintro ⟨⟨hG, hpG⟩, hpS⟩
      have hu : u ∈ S := hpS u (List.mem_cons_of_mem _ p.start_mem_support)
      exact ⟨⟨hG, hu⟩, (ih hu).mpr ⟨hpG, fun v hv => hpS v (List.mem_cons_of_mem _ hv)⟩⟩

private theorem allowed_iff_admissible (he : ∀ u v, edge u v = true ↔ T.G u v)
    (H : Finset (Fin n × Fin n)) {s t : Fin n} (hr : Reachable T.G s t) (p : DWalk s t) :
    Allowed (fun u v => restricted edge (freeze T edge) (referenceTable T edge)[s.val][t.val] H s u v = true) p ↔
      Admissible T (ChainComputedReference.priorities T) H p := by
  let S := (referenceTable T edge)[s.val][t.val]
  let r := reference T (ChainComputedReference.priorities T) s t hr
  have hS (v : Fin n) : v ∈ S ↔ v ∈ r.support := table_mem T edge he hr v
  have hs : s ∈ S := (hS s).mpr r.start_mem_support
  constructor
  · intro hp
    obtain ⟨hpG, hpS⟩ := (allowed_heads p hs).mp
      (allowed_mono (fun u v => (restricted_iff T edge he S H s u v).mp) hp)
    exact ⟨hpG, hr, fun _ hv => (hS _).mp (hpS _ hv)⟩
  · rintro ⟨hpG, _, hpS⟩
    exact allowed_mono (fun u v => (restricted_iff T edge he S H s u v).mpr)
      ((allowed_heads p hs).mpr ⟨hpG, fun v hv => (hS v).mpr (hpS hv)⟩)

def distance (C : FrozenInput n m) (H : Finset (Fin n × Fin n)) (s t : Fin n) : ℕ :=
  ChainDistanceDP.evaluate (restricted edge C C.references[s.val][t.val] H s) (fun v => C.colors[v.val]) s t

theorem distance_eq (he : ∀ u v, edge u v = true ↔ T.G u v)
    (H : Finset (Fin n × Fin n)) (hH : H ⊆ candidates T.G) (s t : Fin n) :
    distance edge (freeze T edge) H s t =
      delta T (ChainComputedReference.priorities T) H s t := by
  classical
  let P := ChainComputedReference.priorities T
  let S := (referenceTable T edge)[s.val][t.val]
  let F := restricted edge (freeze T edge) S H s
  let w := charge (label T.chains)
  have hcolor : (fun v : Fin n => (freeze T edge).colors[v.val]) = label T.chains := by
    funext v
    simp [freeze, ChainComputedFilter.color_eq_label]
  change ChainDistanceDP.evaluate F (fun v => (freeze T edge).colors[v.val]) s t = delta T P H s t
  rw [hcolor]
  change (if value F w (n+1) t n s = n+1 then 0 else
    present (label T.chains s) + value F w (n+1) t n s) = delta T P H s t
  by_cases hr : Reachable T.G s t
  · obtain ⟨p, hp, hpc⟩ := delta_spec T P H hr
    have hlen : p.length < n := by
      simpa only [Fintype.card_fin] using
        (ChainDistance.Context.allowed_isPath (T.graph_acyclic hH s) p hp.1).length_lt
    have hcost : T.count p = present (label T.chains s) + walkCost w p :=
      count_eq_entry_cost T hH p hp.1
    have hc := T.count_le_vertices p
    have hpF := (allowed_iff_admissible T edge he H hr p).mpr hp
    have hv := value_le_walk F w (n+1) t n p hpF hlen.le
    have hlt : value F w (n+1) t n s < n+1 := by omega
    obtain ⟨q, hq, _, hqc⟩ := value_sound F w (n+1) t n s hlt
    have hqa := (allowed_iff_admissible T edge he H hr q).mp hq
    have hlow := delta_le_count T P hqa
    have hqcost : T.count q = present (label T.chains s) + walkCost w q :=
      count_eq_entry_cost T hH q hqa.1
    rw [ite_eq_right hlt.ne]
    omega
  · have hcap : value F w (n+1) t n s = n+1 := by
      apply Nat.le_antisymm (value_le_cap ..)
      by_contra hn
      have hlt : value F w (n+1) t n s < n+1 := by omega
      obtain ⟨p, hp, _, _⟩ := value_sound F w (n+1) t n s hlt
      have hpG : Allowed (augment T.G (T.base ∪ H)) p := allowed_mono
        (fun u v huv => ((restricted_iff T edge he S H s u v).mp huv).1.1) hp
      exact hr ((reachable_augment_iff T.G _ (T.augmentation_legal hH) s t).mp ⟨p, hpG⟩)
    simp [hcap, delta, hr]

def potential (F : FrozenInput n m) (S H : Finset (Fin n × Fin n)) : ℕ :=
  ∑ st ∈ S, distance edge F H st.1 st.2

def stopped (F : FrozenInput n m) (S : Finset (Fin n × Fin n)) (D : ℕ)
    (H : Finset (Fin n × Fin n)) : Bool :=
  decide (∀ st ∈ S, distance edge F H st.1 st.2 ≤ D)

theorem potential_eq (he : ∀ u v, edge u v = true ↔ T.G u v)
    (H : Finset (Fin n × Fin n)) (hH : H ⊆ candidates T.G) :
    potential edge (freeze T edge) (ChainExecutableObjective.demands T edge) H =
      ChainFixedReference.potential T (ChainComputedReference.priorities T) H := by
  simp only [potential, ChainFixedReference.potential, ChainExecutableObjective.demands_eq T edge he,
    distance_eq T edge he H hH]

theorem stopped_iff (he : ∀ u v, edge u v = true ↔ T.G u v) (D : ℕ)
    (H : Finset (Fin n × Fin n)) (hH : H ⊆ candidates T.G) :
    stopped edge (freeze T edge) (ChainExecutableObjective.demands T edge) D H = true ↔
      ChainFixedReference.stopped T (ChainComputedReference.priorities T) D H := by
  simp only [stopped, ChainFixedReference.stopped, decide_eq_true_eq,
    ChainExecutableObjective.demands_eq T edge he, distance_eq T edge he H hH]

end GreedyShortcuts.ChainReferenceObjective
