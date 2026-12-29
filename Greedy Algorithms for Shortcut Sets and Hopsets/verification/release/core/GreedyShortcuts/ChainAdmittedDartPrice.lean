import GreedyShortcuts.ChainFixedRootSuffix
import GreedyShortcuts.ChainMarginalLocality

namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths ChainFirst CanonicalSegments ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem count_across_dart {J : Finset (V × V)} (hJ : J ⊆ candidates T.G)
    {s u v t : V} (h : (⊤ : SimpleGraph V).Adj u v) (p : DWalk s u) (q : DWalk v t)
    (hpq : Allowed (T.graph J s) (p.append (.cons h q))) :
    T.count (p.append (.cons h q)) +
      ((label T.chains u).toFinset ∩ (label T.chains v).toFinset).card =
        T.count p + T.count q := by
  let dart : DWalk u v := .cons h .nil
  have hdart : dart.append q = .cons h q := by simp [dart,Walk.cons_append]
  obtain ⟨hp,hq⟩ := (allowed_append _ p (.cons h q)).mp hpq
  have hsu := T.reachable_from_walk_start hJ p hp p.end_mem_support
  have hqu : Allowed (T.graph J u) (dart.append q) :=
    T.allowed_rebase hJ hsu _ (hdart ▸ hq)
  have hcost : T.count dart = ((label T.chains u).toFinset ∪ (label T.chains v).toFinset).card := by
    simp [count,chainSet,dart]
  have hleft := T.count_append_exact hJ p (.cons h q) hpq
  have hright := T.count_append_exact hJ dart q hqu
  have hsum := Finset.card_union_add_card_inter (label T.chains u).toFinset (label T.chains v).toFinset
  rw [hdart,hcost] at hright
  omega

/-- The exact one-edge price, including uncovered endpoints. Admission is
explicit in the original source's filter. Every old suffix keeps that root. -/
theorem distance_insert_admitted_dart_eq {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u v t : V} (he : (u,v) ∈ candidates T.G) (hsu : Reachable T.G s u)
    (hAllow : label T.chains u = label T.chains v ∨ label T.chains v = none ∨
      first T.chains s v = v)
    (q : DWalk v t) (hq : T.FixedRootSuffixMinimum H s q) :
    T.distance (insert (u,v) H) s t =
      min (T.distance H s t) (T.distance H s u + T.count q -
        ((label T.chains u).toFinset ∩ (label T.chains v).toFinset).card) := by
  let J := insert (u,v) H
  change T.distance J s t = _
  have hJ : J ⊆ candidates T.G := Finset.insert_subset he hH
  obtain ⟨hne,huv⟩ := (mem_candidates T.G _).mp he
  have hst := reachable_trans (reachable_trans hsu huv)
    (T.reachable_from_walk_start hH q hq.1 q.end_mem_support)
  obtain ⟨p,hp,hpc⟩ := T.distance_spec H hsu
  have h : (⊤ : SimpleGraph V).Adj u v := by simpa using hne
  have hDart : T.graph J s u v :=
    ⟨Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),hAllow⟩
  have hmono := T.graph_mono (Finset.subset_insert (u,v) H) s
  have hJoined := (allowed_append (T.graph J s) p (.cons h q)).mpr
    ⟨allowed_mono hmono hp,(allowed_cons _ h q).mpr ⟨hDart,allowed_mono hmono hq.1⟩⟩
  have hprice := T.count_across_dart hJ h p q hJoined
  have hupper := T.distance_le_walk J hst (p.append (.cons h q)) hJoined
  have hcap : T.distance J s t ≤ T.distance H s u + T.count q -
      ((label T.chains u).toFinset ∩ (label T.chains v).toFinset).card := by omega
  apply (le_min (T.distance_antitone s t (Finset.subset_insert _ H)) hcap).antisymm
  by_cases hstrict : T.distance J s t < T.distance H s t
  · obtain ⟨r,hr,hrc⟩ := T.distance_spec J hst
    have hbad : ¬ Allowed (T.graph H s) r := by
      intro hh
      exact (Nat.not_lt_of_ge ((T.distance_le_walk H hst r hh).trans_eq hrc)) hstrict
    obtain ⟨h',p',q',hform,hp',_,hq'⟩ := T.improved_walk_insertion_decomposition hH he r hr hbad
    have hAllowed : Allowed (T.graph J s) (p'.append (.cons h' q')) := hform ▸ hr
    have hcount := T.count_across_dart hJ h' p' q' hAllowed
    rw [← hform,hrc] at hcount
    have hmin := Nat.add_le_add (T.distance_le_walk H hsu p' hp') (hq.2 q' hq')
    have hlower : T.distance H s u + T.count q -
        ((label T.chains u).toFinset ∩ (label T.chains v).toFinset).card ≤ T.distance J s t := by
      omega
    exact (min_le_right _ _).trans hlower
  · exact (min_le_left _ _).trans (Nat.le_of_not_gt hstrict)

/-- A strict improvement must use the new edge between old pieces that
are both admitted under the original filter. -/
theorem strict_insert_has_admitted_route {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u v t : V} (he : (u,v) ∈ candidates T.G) (hst : Reachable T.G s t)
    (hstrict : T.distance (insert (u,v) H) s t < T.distance H s t) :
    Reachable T.G s u ∧
      (label T.chains u = label T.chains v ∨ label T.chains v = none ∨ first T.chains s v = v) ∧
      Reachable (T.graph H s) v t := by
  obtain ⟨w,hw,hd⟩ := T.distance_spec (insert (u,v) H) hst
  have hold : ¬ Allowed (T.graph H s) w := by
    intro hh
    exact (Nat.not_lt_of_ge ((T.distance_le_walk H hst w hh).trans_eq hd)) hstrict
  obtain ⟨_,p,q,_,hp,hNew,hq⟩ := T.improved_walk_insertion_decomposition hH he w hw hold
  exact ⟨T.reachable_from_walk_start hH p hp p.end_mem_support,hNew.2,⟨q,hq⟩⟩

theorem distance_insert_eq_of_no_admitted_route {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u v t : V} (he : (u,v) ∈ candidates T.G) (hst : Reachable T.G s t)
    (hNo : ¬ (Reachable T.G s u ∧
      (label T.chains u = label T.chains v ∨ label T.chains v = none ∨ first T.chains s v = v) ∧
      Reachable (T.graph H s) v t)) :
    T.distance (insert (u,v) H) s t = T.distance H s t := by
  apply (T.distance_antitone s t (Finset.subset_insert _ _)).antisymm
  exact Nat.le_of_not_gt (fun hd => hNo (T.strict_insert_has_admitted_route hH he hst hd))

/-- Added edges with tails unreachable from the suffix start have no
effect on its admitted walks, for any unchanged root filter. -/
theorem allowed_suffix_union_iff_of_unreachable_tails {H Q : Finset (V × V)}
    (hH : H ⊆ candidates T.G) (hQ : Q ⊆ candidates T.G) {s v t : V}
    (hTails : ∀ e ∈ Q, ¬ Reachable T.G v e.1) (p : DWalk v t) :
    Allowed (T.graph (H ∪ Q) s) p ↔ Allowed (T.graph H s) p := by
  constructor
  · intro hp d hd
    obtain ⟨hmem,hAdmit⟩ := hp d hd
    refine ⟨?_,hAdmit⟩
    rcases hmem with hG | hInserted
    · exact Or.inl hG
    rcases Finset.mem_union.mp hInserted with hBase | hOldOrNew
    · exact Or.inr (Finset.mem_union_left _ hBase)
    rcases Finset.mem_union.mp hOldOrNew with hOld | hNew
    · exact Or.inr (Finset.mem_union_right _ hOld)
    exact (hTails d.toProd hNew (T.reachable_from_walk_start
      (Finset.union_subset hH hQ) p hp (p.dart_fst_mem_support_of_mem_darts hd))).elim
  · exact allowed_mono (T.graph_mono Finset.subset_union_left s)

/-- A strict inserted edge ending at or before the suffix start in
original reachability can never appear in that suffix. -/
theorem allowed_suffix_union_iff_of_earlier_heads {H Q : Finset (V × V)}
    (hH : H ⊆ candidates T.G) (hQ : Q ⊆ candidates T.G) {s v t : V}
    (hHeads : ∀ e ∈ Q, Reachable T.G e.2 v) (p : DWalk v t) :
    Allowed (T.graph (H ∪ Q) s) p ↔ Allowed (T.graph H s) p := by
  apply T.allowed_suffix_union_iff_of_unreachable_tails hH hQ _ p
  intro e he hFrom
  obtain ⟨hne,hReach⟩ := (mem_candidates T.G e).mp (hQ he)
  exact hne ((acyclic_iff_reachable_antisymm T.G).mp T.acyclic _ _ hReach
    (reachable_trans (hHeads e he) hFrom))

end GreedyShortcuts.ChainDistance.Context
