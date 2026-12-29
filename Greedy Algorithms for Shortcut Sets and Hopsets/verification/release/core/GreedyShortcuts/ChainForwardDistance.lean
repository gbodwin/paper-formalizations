import GreedyShortcuts.FiniteDAGForwardDP
import GreedyShortcuts.ChainExecutableObjective

/-! Topological relaxation gives all distances from each original
source in one row. It retains the original source's filter. -/

namespace GreedyShortcuts.ChainForwardDistance

open Finset SimpleGraph DirectedPaths ChainTransitionCost
open LinearDistancePreservers.ConsistentTiebreaking

variable {n m : ℕ}

def originalReach (edge : Fin n → Fin n → Bool) : Vector (Vector Bool n) n :=
  Vector.ofFn fun s =>
    let values := FiniteDAGForwardDP.rows edge (fun _ _ => 1) (n+1) s n
    Vector.ofFn fun t => decide (values[t] < n+1)

theorem originalReach_get (edge : Fin n → Fin n → Bool) (s t : Fin n)
    (horder : ∀ u v, u ≠ v → edge u v = true → u < v) :
    (originalReach edge)[s][t] = FiniteReachabilityDP.reaches edge s t := by
  have h := FiniteDAGForwardDP.price_eq_horizon edge (fun _ _ => 1) (n+1) horder s t
  simpa [originalReach, FiniteReachabilityDP.reaches, FiniteDAGForwardDP.price] using
    congrArg (fun x : ℕ => decide (x < n+1)) h

def distanceRow (edge : Fin n → Fin n → Bool) (color : Fin n → Option (Fin m))
    (s : Fin n) : Vector ℕ n :=
  let values := FiniteDAGForwardDP.rows edge (charge color) (n+1) s n
  let initial := present (color s)
  Vector.ofFn fun t => if values[t] = n+1 then 0 else initial + values[t]

theorem distanceRow_get (edge : Fin n → Fin n → Bool) (color : Fin n → Option (Fin m))
    (s t : Fin n) (horder : ∀ u v, u ≠ v → edge u v = true → u < v) :
    (distanceRow edge color s)[t] = ChainDistanceDP.evaluate edge color s t := by
  have h := FiniteDAGForwardDP.price_eq_horizon edge (charge color) (n+1) horder s t
  let start := present (color s)
  let decode := fun x : ℕ => if x = n+1 then 0 else start + x
  let getPrice := FiniteDAGForwardDP.price edge (charge color) (n+1) s n
  change (Vector.ofFn (fun v : Fin n => decode (getPrice v)))[t.val] =
    decode (FiniteDistanceDP.value edge (charge color) (n+1) t n s)
  rw [Vector.getElem_ofFn]
  exact congrArg decode h

theorem strict_of_reachable {G : Fin n → Fin n → Prop}
    (horder : ∀ a b, a ≠ b → G a b → a < b) {u v : Fin n}
    (hne : u ≠ v) (hr : Reachable G u v) : u < v := by
  obtain ⟨p, hp⟩ := hr
  apply lt_of_le_of_ne _ hne
  clear hne
  induction p with
  | nil => exact le_rfl
  | @cons a b t ha p ih =>
    obtain ⟨hab, hp⟩ := (allowed_cons G ha p).mp hp
    exact (horder a b ha.ne hab).le.trans (ih hp)

theorem filtered_order (T : ChainDistance.Context (Fin n) (Fin m))
    {H : Finset (Fin n × Fin n)} (hH : H ⊆ candidates T.G)
    (horder : ∀ a b, a ≠ b → T.G a b → a < b) (s : Fin n)
    {u v : Fin n} (hne : u ≠ v) (he : T.graph H s u v) : u < v := by
  apply strict_of_reachable horder hne
  exact (reachable_augment_iff T.G _ (T.augmentation_legal hH) u v).mp (reachable_edge he.1)

theorem distanceRow_eq_original (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ T.G u v)
    (horder : ∀ u v, u ≠ v → T.G u v → u < v)
    (H : Finset (Fin n × Fin n)) (hH : H ⊆ candidates T.G) (s t : Fin n) :
    (distanceRow (ChainComputedFilter.filtered T edge H s) (ChainComputedFilter.color T) s)[t] =
      T.distance H s t := by
  have hOrdered : ∀ u v, u ≠ v → ChainComputedFilter.filtered T edge H s u v = true → u < v :=
    fun u v hne h => filtered_order T hH horder s hne
      ((ChainComputedFilter.filtered_iff T edge he H s u v).mp h)
  exact (distanceRow_get _ _ _ _ hOrdered).trans
    (ChainExecutableObjective.distance_eq T edge he H hH s t)

end GreedyShortcuts.ChainForwardDistance
