import GreedyShortcuts.ChainFixedReference
import GreedyShortcuts.ChainComputedFilter
import GreedyShortcuts.FiniteExecutableGreedy

/-! Compute the frozen reference paths from Boolean adjacency and chain data.
The chain predecessor has priority, and remaining ties use vertex order. -/
namespace GreedyShortcuts.ChainComputedReference

open SimpleGraph DirectedPaths ChainFixedReference
open LinearDistancePreservers.ConsistentTiebreaking

variable {n m : ℕ} (T : ChainDistance.Context (Fin n) (Fin m))

private def preferred (u v : Fin n) : Bool :=
  decide (∃ (c : Fin m) (i j : Fin (T.chains c).length),
    i.val + 1 = j.val ∧ (T.chains c).node i = u ∧ (T.chains c).node j = v)

private theorem preferred_iff (u v : Fin n) : preferred T u v = true ↔ Preferred T u v := by
  simp only [preferred, decide_eq_true_eq, Preferred]

private def rank (v u : Fin n) : ℕ := if preferred T u v then 0 else u.val + 1

/-- One computable incoming order satisfying the required predecessor rule. -/
def priorities : Priorities T where
  rank := rank T
  injective := by
    intro v u w he
    by_cases hu : preferred T u v = true <;> by_cases hw : preferred T w v = true
    · exact preferred_unique T ((preferred_iff T u v).mp hu) ((preferred_iff T w v).mp hw)
    · simp [rank, hu, hw] at he
    · simp [rank, hu, hw] at he
    · exact Fin.ext (by simpa [rank, hu, hw] using he)
  first := by
    intro u v h w
    simp [rank, (preferred_iff T u v).mpr h]

variable (edge : Fin n → Fin n → Bool)

private def eligible (s v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun u =>
    FiniteReachabilityDP.reaches edge s u && (edge u v || decide ((u,v) ∈ T.base)) &&
      decide (u ≠ v)

private theorem mem_eligible (he : ∀ u v, edge u v = true ↔ T.G u v) (s v u : Fin n) :
    u ∈ eligible T edge s v ↔ Reachable (baseGraph T) s u ∧ baseGraph T u v ∧ u ≠ v := by
  simp only [eligible, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, FiniteReachabilityDP.reaches_iff T.G T.acyclic edge he,
    ChainFixedReference.base_reach_iff, baseGraph, augment, he]
  tauto

private def predecessor (s v : Fin n) : Option (Fin n) :=
  FiniteExecutableGreedy.select (rank T v) (eligible T edge s v)

private theorem predecessor_of_ranked (he : ∀ u v, edge u v = true ↔ T.G u v)
    {s u v : Fin n} {p : DWalk s u} {h : (⊤ : SimpleGraph (Fin n)).Adj u v}
    (hp : Ranked T (priorities T) (p.concat h)) : predecessor T edge s v = some u := by
  obtain ⟨hpart, huv, hmin⟩ := ranked_concat T (priorities T) hp
  have hu := (mem_eligible T edge he s v u).mpr ⟨⟨p, hpart.1⟩, huv, h.ne⟩
  cases hsel : predecessor T edge s v with
  | none =>
    have hnil := (FiniteExecutableGreedy.select_none_iff _ _).mp hsel
    simp [hnil] at hu
  | some w =>
    have hspec := FiniteExecutableGreedy.select_spec _ _ hsel
    obtain ⟨hsw, hwv, hne⟩ := (mem_eligible T edge he s v w).mp hspec.1
    have hw := (priorities T).injective v (le_antisymm (hmin w hsw hwv hne) (hspec.2 u hu))
    exact congrArg some hw.symm

/-- Walk backwards from the target, using at most one call per vertex of
the simple reference path. Unreachable pairs need no reference. -/
private def vertices (pred : Fin n → Option (Fin n)) (s : Fin n) : ℕ → Fin n → List (Fin n)
  | 0, _ => []
  | k + 1, v =>
    if s = v then [s] else
      match pred v with
      | none => []
      | some u => vertices pred s k u ++ [v]

private theorem vertices_eq_support (he : ∀ u v, edge u v = true ↔ T.G u v)
    {s t : Fin n} (p : DWalk s t) (hp : Ranked T (priorities T) p)
    (k : ℕ) (hk : p.length < k) :
    vertices (predecessor T edge s) s k t = p.support := by
  induction p using Walk.concatRec generalizing k with
  | Hnil =>
    cases k with
    | zero => simp at hk
    | succ k => simp [vertices]
  | @Hconcat s u v p h ih =>
    have hsv : s ≠ v := by
      intro heq
      subst v
      have hzero := base_acyclic T _ (p.concat h) hp.1
      simp at hzero
    cases k with
    | zero => simp at hk
    | succ k =>
      have hlen : p.length < k := by simpa using hk
      have hpart := (ranked_concat T (priorities T) hp).1
      simp only [vertices, ite_eq_right hsv, predecessor_of_ranked T edge he hp, Walk.support_concat]
      rw [ih hpart k hlen]

def referenceVertices (s t : Fin n) : List (Fin n) :=
  vertices (predecessor T edge s) s n t

theorem referenceVertices_eq (he : ∀ u v, edge u v = true ↔ T.G u v)
    {s t : Fin n} (hr : Reachable T.G s t) :
    referenceVertices T edge s t = (reference T (priorities T) s t hr).support := by
  let p := reference T (priorities T) s t hr
  have hp := reference_ranked T (priorities T) s t hr
  have hlen := (ChainDistance.Context.allowed_isPath (base_acyclic T) p hp.1).length_lt
  exact vertices_eq_support T edge he p hp n (by simpa only [Fintype.card_fin] using hlen)

end GreedyShortcuts.ChainComputedReference
