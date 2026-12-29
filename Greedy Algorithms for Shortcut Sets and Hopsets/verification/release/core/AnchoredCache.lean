import GreedyShortcuts.ChainForwardScore
import GreedyShortcuts.ChainAdmittedDartPrice

/- Source-indexed all-pairs prices for the unmodified raw objective. -/
namespace GreedyShortcuts.AnchoredCache
open Finset DirectedPaths ChainFirst ChainForwardScore ChainForwardDistance
open ChainTransitionCost FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking
variable {n m : ℕ}

abbrev Table (n : ℕ) := Vector (Vector (Vector (Option ℕ) n) n) n

def cache (P : Prepared n m) (H : Finset (Fin n × Fin n)) : Table n :=
  let matrix := stateEdges P H
  Vector.ofFn fun s =>
    Vector.ofFn fun y =>
      let row := FiniteDAGForwardDP.rows (filtered P matrix s)
        (charge (fun w => P.labels[w])) (n+1) y n
      Vector.ofFn fun t =>
        if row[t] < n+1 then some (present P.labels[y] + row[t]) else none

def after (P : Prepared n m) (A : Table n) (s t u v : Fin n) : ℕ :=
  let old := A[s.val][s.val][t.val].getD 0
  if P.labels[u] = P.labels[v] ∨ P.labels[v] = none ∨ startEntry P s v = v then
    match A[s.val][s.val][u.val], A[s.val][v.val][t.val] with
    | some a, some b => min old (a + b - (P.labels[u].toFinset ∩ P.labels[v].toFinset).card)
    | _, _ => old
  else old

def score (P : Prepared n m) (A : Table n) (e : Fin n × Fin n) : ℕ :=
  ∑ s : Fin n, ∑ t : Fin n, if demand P s t then after P A s t e.1 e.2 else 0

variable (T : ChainDistance.Context (Fin n) (Fin m)) (edge : Fin n → Fin n → Bool)
  (he : ∀ u v, edge u v = true ↔ T.G u v)
  (ho : ∀ u v, u ≠ v → edge u v = true → u < v)
  (H : Finset (Fin n × Fin n)) (hH : H ⊆ candidates T.G)
local notation "P₀" => prepare T edge
local notation "A₀" => cache P₀ H

include he ho hH in
theorem cache_spec (s y t : Fin n) (hy : Reachable T.G s y) :
    match A₀[s.val][y.val][t.val] with
    | none => ¬ Reachable (T.graph H s) y t
    | some b => ∃ p : DWalk y t, T.FixedRootSuffixMinimum H s p ∧ T.count p = b := by
  let E := filtered P₀ (stateEdges P₀ H) s
  let c := label T.chains
  have hE (u v : Fin n) : E u v = true ↔ T.graph H s u v := by
    dsimp only [E]
    rw [filtered_eq T edge ho]
    exact ChainComputedFilter.filtered_iff T edge he H s u v
  have hc : (fun v => (P₀).labels[v]) = c := funext fun v =>
    (label_get T edge v).trans (ChainComputedFilter.color_eq_label T v)
  have hord (u v : Fin n) (hne : u ≠ v) (h : E u v = true) : u < v :=
    filtered_order T hH (fun a b hne hg => ho a b hne ((he a b).mpr hg)) s hne ((hE u v).mp h)
  let z := value E (charge c) (n+1) t n y
  have hz : A₀[s.val][y.val][t.val] = if z < n+1 then some (present (c y) + z) else none := by
    have hr := FiniteDAGForwardDP.price_eq_horizon E (charge c) (n+1) hord y t
    unfold FiniteDAGForwardDP.price at hr
    unfold cache
    simp only [Vector.getElem_ofFn]
    simp only [hc,congrFun hc y]
    change (if (FiniteDAGForwardDP.rows E (charge c) (n+1) y n)[t] < n+1 then
      some (present (c y) + (FiniteDAGForwardDP.rows E (charge c) (n+1) y n)[t]) else none) = _
    rw [hr]
  have cost (p : DWalk y t) (hp : Allowed (T.graph H s) p) :
      present (c y) + z ≤ T.count p ∧ z < n+1 := by
    have hlen : p.length < n := by
      simpa only [Fintype.card_fin] using
        (ChainDistance.Context.allowed_isPath (T.graph_acyclic hH s) p hp).length_lt
    have hbase := count_eq_entry_cost T hH p (T.allowed_rebase hH hy p hp)
    have hb := T.count_le_vertices p
    have hpE : Allowed (fun u v => E u v = true) p := allowed_mono (fun u v h => (hE u v).mpr h) hp
    have hle : z ≤ walkCost (charge c) p := value_le_walk E _ (n+1) t n p hpE (by omega)
    change T.count p = present (c y) + walkCost (charge c) p at hbase
    omega
  rw [hz]
  split_ifs with h
  · obtain ⟨p,hp,_,hcost⟩ := value_sound E (charge c) (n+1) t n y h
    have ha : Allowed (T.graph H s) p := allowed_mono (fun u v h => (hE u v).mp h) hp
    have hcount : T.count p = present (c y) + z := by
      rw [count_eq_entry_cost T hH p (T.allowed_rebase hH hy p ha)]
      exact congrArg (present (c y) + ·) hcost
    exact ⟨p,⟨ha,fun r hr => hcount.trans_le (cost r hr).1⟩,hcount⟩
  · exact fun ⟨p,hp⟩ => h (cost p hp).2

include he ho hH
theorem base_lookup (s t : Fin n) :
    letI : Decidable (Reachable T.G s t) := Classical.propDecidable _
    A₀[s.val][s.val][t.val] = if Reachable T.G s t then some (T.distance H s t) else none := by
  classical
  have h := cache_spec T edge he ho H hH s s t (reachable_refl _ _)
  cases e : A₀[s.val][s.val][t.val] with
  | none =>
    rw [e] at h
    split
    · rename_i hr
      obtain ⟨p,hp,_⟩ := T.distance_spec H hr
      exact (h ⟨p,hp⟩).elim
    · rfl
  | some b =>
    rw [e] at h
    obtain ⟨p,⟨hp,hm⟩,hb⟩ := h
    have hr := T.reachable_from_walk_start hH p hp p.end_mem_support
    obtain ⟨q,hq,hqc⟩ := T.distance_spec H hr
    have hd := T.distance_le_walk H hr p hp
    have hle := hm q hq
    simp [hr,show b = T.distance H s t by omega]

theorem after_eq (s t u v : Fin n) (hst : Reachable T.G s t) (huv : (u,v) ∈ candidates T.G) :
    after P₀ A₀ s t u v = T.distance (insert (u,v) H) s t := by
  classical
  have hc (a : Fin n) : (P₀).labels[a] = label T.chains a :=
    (label_get T edge a).trans (ChainComputedFilter.color_eq_label T a)
  unfold after
  simp only [base_lookup T edge he ho H hH s t,hst,↓reduceIte,Option.getD_some,
    hc,startEntry_eq T edge ho,ChainComputedFilter.first_eq T edge he]
  split_ifs with ha
  · rw [base_lookup T edge he ho H hH s u]
    split_ifs with hr
    · have hv := reachable_trans hr ((mem_candidates T.G _).mp huv).2
      have h := cache_spec T edge he ho H hH s v t hv
      cases e : A₀[s.val][v.val][t.val] with
      | none =>
        rw [e] at h
        exact (T.distance_insert_eq_of_no_admitted_route hH huv hst (fun hh => h hh.2.2)).symm
      | some b =>
        rw [e] at h
        obtain ⟨p,hp,hb⟩ := h
        subst b
        exact (T.distance_insert_admitted_dart_eq hH huv hr ha p hp).symm
    · exact (T.distance_insert_eq_of_no_admitted_route hH huv hst (fun hh => hr hh.1)).symm
  · exact (T.distance_insert_eq_of_no_admitted_route hH huv hst (fun hh => ha hh.2.1)).symm

theorem score_eq (e : Fin n × Fin n) (h : e ∈ candidates T.G) :
    score P₀ A₀ e = T.potential (insert e H) := by
  classical
  unfold score ChainDistance.Context.potential
  have hF : (Finset.univ : Finset (Fin n × Fin n)).filter (fun st => st ∈ T.important) = T.important :=
    Finset.filter_univ_mem _
  rw [← hF, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [demand_iff T edge ho he]
  split_ifs with hst
  · exact after_eq T edge he ho H hH s t e.1 e.2 (T.important_spec hst).1 h
  · rfl
end GreedyShortcuts.AnchoredCache
