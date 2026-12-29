import GreedyShortcuts.ChainForwardDistance
import GreedyShortcuts.ChainExecutableGreedy

/-! Cache the actual original reachability and first entries once. Each
candidate score then evaluates one forward distance row per original source.
The cache contains no prices that depend on the insertion state. -/

namespace GreedyShortcuts.ChainForwardScore

open Finset DirectedPaths ChainFirst ChainComputedFilter ChainForwardDistance

variable {n m : ℕ}

structure Prepared (n m : ℕ) where
  baseEdges : Vector (Vector Bool n) n
  labels : Vector (Option (Fin m)) n
  entries : Vector (Vector (Option (Fin n)) m) n
  choices : List (Fin n × Fin n)

private def tableIndices (T : ChainDistance.Context (Fin n) (Fin m))
    (reach : Vector (Vector Bool n) n) (s : Fin n) (c : Fin m) : Finset (Fin (T.chains c).length) :=
  Finset.univ.filter (fun i => reach[s][(T.chains c).node i] = true)

private def tableEntry (T : ChainDistance.Context (Fin n) (Fin m))
    (reach : Vector (Vector Bool n) n) (s : Fin n) (c : Fin m) : Option (Fin n) :=
  let live := tableIndices T reach s c
  if h : live.Nonempty then some ((T.chains c).node (live.min' h)) else none

def prepareFromReach (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (reach : Vector (Vector Bool n) n) : Prepared n m :=
  { baseEdges := Vector.ofFn (fun u => Vector.ofFn (fun v => edge u v || decide ((u,v) ∈ T.base)))
    labels := Vector.ofFn (color T)
    entries := Vector.ofFn (fun s => Vector.ofFn (tableEntry T reach s))
    choices := ((List.finRange n).flatMap (fun s => (List.finRange n).map (fun t => (s,t)))).filter
      (fun st => decide (st.1 ≠ st.2) && reach[st.1][st.2]) }

def prepare (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) : Prepared n m :=
  prepareFromReach T edge (originalReach edge)

def stateEdges (P : Prepared n m) (H : Finset (Fin n × Fin n)) : Vector (Vector Bool n) n :=
  Vector.ofFn (fun u => Vector.ofFn (fun v => P.baseEdges[u][v] || decide ((u,v) ∈ H)))

def startEntry (P : Prepared n m) (s v : Fin n) : Fin n :=
  match P.labels[v] with
  | none => s
  | some c => (P.entries[s][c]).getD s

def filtered (P : Prepared n m) (matrix : Vector (Vector Bool n) n) (s u v : Fin n) : Bool :=
  matrix[u][v] && decide (P.labels[u] = P.labels[v] ∨ P.labels[v] = none ∨ startEntry P s v = v)

def demand (P : Prepared n m) (s t : Fin n) : Bool :=
  match P.labels[t] with
  | none => false
  | some c => decide (P.entries[s][c] = some t)

def sourceRow (P : Prepared n m) (matrix : Vector (Vector Bool n) n) (s : Fin n) : Vector ℕ n :=
  distanceRow (filtered P matrix s) (fun v => P.labels[v]) s

def potentialWithRows (P : Prepared n m)
    (rows : Vector (Vector Bool n) n → Fin n → Vector ℕ n) (H : Finset (Fin n × Fin n)) : ℕ :=
  let matrix := stateEdges P H
  ∑ s : Fin n,
    let row := rows matrix s
    ∑ t : Fin n, if demand P s t then row[t] else 0

def potential (P : Prepared n m) (H : Finset (Fin n × Fin n)) : ℕ :=
  potentialWithRows P (sourceRow P) H

def stoppedWithRows (P : Prepared n m)
    (rows : Vector (Vector Bool n) n → Fin n → Vector ℕ n) (D : ℕ) (H : Finset (Fin n × Fin n)) : Bool :=
  let matrix := stateEdges P H
  (List.finRange n).all fun s =>
    let row := rows matrix s
    (List.finRange n).all fun t => !demand P s t || decide (row[t] ≤ D)

def stopped (P : Prepared n m) (D : ℕ) (H : Finset (Fin n × Fin n)) : Bool :=
  stoppedWithRows P (sourceRow P) D H

def output (P : Prepared n m) (D : ℕ) : Finset (Fin n × Fin n) :=
  FiniteExecutableGreedy.runUntil P.choices (potential P) (stopped P D) P.choices.toFinset.card ∅

section Reachability
variable (T : ChainDistance.Context (Fin n) (Fin m)) (edge : Fin n → Fin n → Bool)
variable (reach : Vector (Vector Bool n) n)
variable (hReach : ∀ s t, reach[s][t] = FiniteReachabilityDP.reaches edge s t)

theorem label_get_fromReach (v : Fin n) : (prepareFromReach T edge reach).labels[v] = color T v := by
  simp [prepareFromReach]

include hReach

theorem entry_get_fromReach (s : Fin n) (c : Fin m) :
    (prepareFromReach T edge reach).entries[s][c] =
      if h : (indices T edge s c).Nonempty then some ((T.chains c).node ((indices T edge s c).min' h))
      else none := by
  have hIndices : tableIndices T reach s c = indices T edge s c := by
    ext i
    simp [tableIndices, indices]
    exact hReach s ((T.chains c).node i)
  simp [prepareFromReach, tableEntry, hIndices]

theorem choices_eq_fromReach : (prepareFromReach T edge reach).choices = ChainExecutableGreedy.choices edge := by
  simp only [prepareFromReach, ChainExecutableGreedy.choices, FiniteReachabilityDP.closureEdges]
  congr 1
  funext st
  rw [hReach st.1 st.2, FiniteReachabilityDP.table_reaches]

theorem startEntry_eq_fromReach (s v : Fin n) :
    startEntry (prepareFromReach T edge reach) s v = ChainComputedFilter.first T edge s v := by
  unfold startEntry ChainComputedFilter.first
  rw [label_get_fromReach]
  cases hc : color T v with
  | none => rfl
  | some c =>
    change ((prepareFromReach T edge reach).entries[s][c]).getD s = earliest T edge s c
    rw [entry_get_fromReach T edge reach hReach]
    by_cases h : (indices T edge s c).Nonempty <;> simp [earliest, h]

theorem filtered_eq_fromReach (H : Finset (Fin n × Fin n)) (s u v : Fin n) :
    filtered (prepareFromReach T edge reach) (stateEdges (prepareFromReach T edge reach) H) s u v =
      ChainComputedFilter.filtered T edge H s u v := by
  apply Bool.eq_iff_iff.mpr
  unfold filtered ChainComputedFilter.filtered
  simp only [label_get_fromReach, startEntry_eq_fromReach T edge reach hReach, Bool.and_eq_true, decide_eq_true_eq]
  simp [stateEdges, prepareFromReach, Bool.or_eq_true, or_assoc, Finset.mem_union]

private theorem entry_some_iff_fromReach (s : Fin n) (c : Fin m) (t : Fin n) :
    (prepareFromReach T edge reach).entries[s][c] = some t ↔
      (indices T edge s c).Nonempty ∧ earliest T edge s c = t := by
  rw [entry_get_fromReach T edge reach hReach]
  by_cases h : (indices T edge s c).Nonempty <;> simp [earliest, h]

theorem demand_iff_fromReach (he : ∀ u v, edge u v = true ↔ T.G u v) (s t : Fin n) :
    demand (prepareFromReach T edge reach) s t = true ↔ (s,t) ∈ T.important := by
  constructor
  · intro h
    unfold demand at h
    rw [label_get_fromReach] at h
    cases hc : color T t with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, decide_eq_true_eq] at h
      obtain ⟨hLive, hFirst⟩ := (entry_some_iff_fromReach T edge reach hReach s c t).mp h
      refine Finset.mem_image.mpr ⟨(s,c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact (indices_eq T edge he s c) ▸ hLive
      · exact Prod.ext rfl ((earliest_eq T edge he s c).symm.trans hFirst)
  · intro h
    obtain ⟨⟨u,c⟩, hLive, hEq⟩ := Finset.mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hLive := (Finset.mem_filter.mp hLive).2
    have hC := (color_eq_label T (entry T.chains u c)).trans (T.entry_spec hLive).2
    unfold demand
    rw [label_get_fromReach, hC, decide_eq_true_eq, entry_some_iff_fromReach T edge reach hReach]
    exact ⟨(indices_eq T edge he u c).symm ▸ hLive, earliest_eq T edge he u c⟩

theorem potentialWithRows_eq (he : ∀ u v, edge u v = true ↔ T.G u v)
    (H : Finset (Fin n × Fin n))
    (rows : Vector (Vector Bool n) n → Fin n → Vector ℕ n)
    (hRows : ∀ s t, (rows (stateEdges (prepareFromReach T edge reach) H) s)[t] = T.distance H s t) :
    potentialWithRows (prepareFromReach T edge reach) rows H = T.potential H := by
  classical
  unfold potentialWithRows ChainDistance.Context.potential
  simp only [hRows, demand_iff_fromReach T edge reach hReach he]
  have hF : (Finset.univ : Finset (Fin n × Fin n)).filter (fun st => st ∈ T.important) = T.important :=
    Finset.filter_univ_mem _
  rw [← hF, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  simp

theorem stoppedWithRows_iff (he : ∀ u v, edge u v = true ↔ T.G u v) (D : ℕ)
    (H : Finset (Fin n × Fin n))
    (rows : Vector (Vector Bool n) n → Fin n → Vector ℕ n)
    (hRows : ∀ s t, (rows (stateEdges (prepareFromReach T edge reach) H) s)[t] = T.distance H s t) :
    stoppedWithRows (prepareFromReach T edge reach) rows D H = true ↔ T.stopped D H := by
  simp [stoppedWithRows, ChainDistance.Context.stopped, List.all_eq_true, hRows, Bool.or_eq_true,
    Bool.eq_false_iff, demand_iff_fromReach T edge reach hReach he]
  constructor
  · intro h s t ht
    exact (h s t).resolve_left (fun hMiss => hMiss ht)
  · intro h s t
    by_cases ht : (s,t) ∈ T.important
    · exact Or.inr (h s t ht)
    · exact Or.inl ht

end Reachability

section Correctness
variable (T : ChainDistance.Context (Fin n) (Fin m)) (edge : Fin n → Fin n → Bool)
variable (horder : ∀ u v, u ≠ v → edge u v = true → u < v)

theorem label_get (v : Fin n) : (prepare T edge).labels[v] = color T v :=
  label_get_fromReach T edge _ v

include horder

theorem entry_get (s : Fin n) (c : Fin m) :
    (prepare T edge).entries[s][c] =
      if h : (indices T edge s c).Nonempty then some ((T.chains c).node ((indices T edge s c).min' h))
      else none :=
  entry_get_fromReach T edge _ (fun u v => originalReach_get edge u v horder) s c

theorem choices_eq : (prepare T edge).choices = ChainExecutableGreedy.choices edge :=
  choices_eq_fromReach T edge _ (fun u v => originalReach_get edge u v horder)

theorem startEntry_eq (s v : Fin n) :
    startEntry (prepare T edge) s v = ChainComputedFilter.first T edge s v :=
  startEntry_eq_fromReach T edge _ (fun u v => originalReach_get edge u v horder) s v

theorem filtered_eq (H : Finset (Fin n × Fin n)) (s u v : Fin n) :
    filtered (prepare T edge) (stateEdges (prepare T edge) H) s u v =
      ChainComputedFilter.filtered T edge H s u v :=
  filtered_eq_fromReach T edge _ (fun a b => originalReach_get edge a b horder) H s u v

theorem demand_iff (he : ∀ u v, edge u v = true ↔ T.G u v) (s t : Fin n) :
    demand (prepare T edge) s t = true ↔ (s,t) ∈ T.important :=
  demand_iff_fromReach T edge _ (fun u v => originalReach_get edge u v horder) he s t

theorem sourceRow_eq_original (he : ∀ u v, edge u v = true ↔ T.G u v)
    (H : Finset (Fin n × Fin n)) (hH : H ⊆ candidates T.G) (s t : Fin n) :
    (sourceRow (prepare T edge) (stateEdges (prepare T edge) H) s)[t] = T.distance H s t := by
  unfold sourceRow
  have hFiltered := funext (fun u => funext (fun v => filtered_eq T edge horder H s u v))
  have hColor := funext (label_get T edge)
  rw [hFiltered, hColor]
  exact distanceRow_eq_original T edge he (fun u v hn h => horder u v hn ((he u v).mpr h)) H hH s t

theorem potential_eq (he : ∀ u v, edge u v = true ↔ T.G u v)
    (H : Finset (Fin n × Fin n)) (hH : H ⊆ candidates T.G) :
    potential (prepare T edge) H = T.potential H :=
  potentialWithRows_eq T edge _ (fun u v => originalReach_get edge u v horder) he H _
    (sourceRow_eq_original T edge horder he H hH)

theorem stopped_iff (he : ∀ u v, edge u v = true ↔ T.G u v) (D : ℕ)
    (H : Finset (Fin n × Fin n)) (hH : H ⊆ candidates T.G) :
    stopped (prepare T edge) D H = true ↔ T.stopped D H :=
  stoppedWithRows_iff T edge _ (fun u v => originalReach_get edge u v horder) he D H _
    (sourceRow_eq_original T edge horder he H hH)

theorem represents (he : ∀ u v, edge u v = true ↔ T.G u v) (D : ℕ) (hD : 2 ≤ D) :
    FiniteExecutableGreedy.Represents (T.algorithm D hD) (prepare T edge).choices
      (potential (prepare T edge)) (stopped (prepare T edge) D) where
  choices_iff e := by rw [choices_eq T edge horder]; exact ChainExecutableGreedy.choices_iff T edge he e
  score_eq := potential_eq T edge horder he
  stopped_iff := stopped_iff T edge horder he D

theorem output_spec (he : ∀ u v, edge u v = true ↔ T.G u v) (D : ℕ) (hD : 2 ≤ D) :
    output (prepare T edge) D ⊆ candidates T.G ∧ T.stopped D (output (prepare T edge) D) := by
  rw [output, FiniteExecutableGreedy.runUntil_eq_run]
  have h := represents T edge horder he D hD
  exact ⟨h.run_legal _, h.run_terminates⟩

end Correctness
end GreedyShortcuts.ChainForwardScore
