import GreedyShortcuts.ChainGuard
import GreedyShortcuts.ChainFixedRootSlack
import GreedyShortcuts.ChainWindowRoutes

/-! A short rebased demand supplies a real earlier-rank ancestor that
the rebased source cannot reach, even when root ranks are not isotone. -/

namespace GreedyShortcuts.ChainDistance.Context
open Finset SimpleGraph DirectedPaths CanonicalSegments ChainFirst ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- An original-source shortest prefix provides every intermediate rank
with an admitted continuation from that rank to the endpoint. -/
theorem rank_cut_admitted_ancestor {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s v : V} (hv : Reachable T.G s v) {k : ℕ} (hk : 0 < k)
    (hkv : k ≤ T.distance H s v) :
    ∃ p, (s,p) ∈ T.important ∧ T.distance H s p = k ∧ Reachable (T.graph H s) p v := by
  obtain ⟨p,hp,hm⟩ := T.distance_spec H hv
  obtain ⟨i,_hi,hc,hip⟩ := T.exists_entry_level hH p hp k hk (hkv.trans_eq hm.symm)
  refine ⟨p.getVert i,hip,(T.minimum_take hH p hp hm i).symm.trans hc,?_⟩
  exact ⟨p.drop i,allowed_subwalk hp (p.isSubwalk_drop i)⟩

theorem rank_cut_entry_ancestor {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s v : V} (hr : Reachable T.G s v) {k : ℕ} (hk : 0 < k)
    (hkv : k ≤ T.distance H s v) :
    ∃ p, (s,p) ∈ T.important ∧ T.distance H s p = k ∧ Reachable T.G p v := by
  obtain ⟨p,hip,hRank,q,hq⟩ := T.rank_cut_admitted_ancestor hH hr hk hkv
  exact ⟨p,hip,hRank,T.reachable_from_walk_start hH q hq q.end_mem_support⟩

/-- The missing ancestor in a rank descent can be picked inside the
admitted suffix cone, even though the tested pivot is rebased. -/
theorem rank_cut_admitted_avoidance {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u v : V} (hsu : Reachable T.G s u) (hv : (s,v) ∈ T.important)
    (R : ℕ) (hGap : T.distance H s u + R < T.distance H s v)
    (hShort : Reachable T.G u v → T.distance H u v ≤ R) :
    ∃ p, (s,p) ∈ T.important ∧ T.distance H s p = T.distance H s v - R ∧
      Reachable (T.graph H s) p v ∧ ¬ Reachable T.G u p := by
  have hPos : 0 < T.distance H s v - R := by omega
  by_cases huv : Reachable T.G u v
  · obtain ⟨q,hq,hqMin⟩ := T.distance_spec H huv
    have hCost : T.count q ≤ R := hqMin.trans_le (hShort huv)
    have hBad : ¬ Allowed (T.graph H s) q := by
      intro hAdmit
      have hTriangle := T.distance_add_waypoint_label_le hH hsu q hAdmit
      omega
    obtain ⟨a,b,haq,hab,hnb,r,hr,hrAdmit⟩ := last_disallowed_edge_with_tail q hq hBad
    obtain ⟨z,hzi,hWitness,hMissing,hPrice⟩ := T.last_dart_guard hH hsu q hq haq hab hnb r hr hrAdmit
    obtain ⟨_,_,hzb,_,_,_,hSame,_⟩ := hWitness
    obtain ⟨c,hzc⟩ := T.important_covered hzi
    obtain ⟨w,_,hwAdmit⟩ := T.internal_route_all_sources H hzb hzc (hSame.symm.trans hzc)
    have hzv : Reachable (T.graph H s) z v :=
      ⟨w.append r,(allowed_append _ _ _).mpr ⟨hwAdmit s,hrAdmit⟩⟩
    have hRank : T.distance H s v - R ≤ T.distance H s z := by omega
    obtain ⟨p,hpi,hpRank,hpz⟩ := T.rank_cut_admitted_ancestor hH
      (T.important_spec hzi).1 hPos hRank
    have hpzOriginal : Reachable T.G p z := by
      obtain ⟨route,hRoute⟩ := hpz
      exact T.reachable_from_walk_start hH route hRoute route.end_mem_support
    exact ⟨p,hpi,hpRank,reachable_trans hpz hzv,fun hup => hMissing (reachable_trans hup hpzOriginal)⟩
  · obtain ⟨p,hpi,hpRank,hpv⟩ := T.rank_cut_admitted_ancestor hH
      (T.important_spec hv).1 hPos (Nat.sub_le _ _)
    have hpvOriginal : Reachable T.G p v := by
      obtain ⟨route,hRoute⟩ := hpv
      exact T.reachable_from_walk_start hH route hRoute route.end_mem_support
    exact ⟨p,hpi,hpRank,hpv,fun hup => huv (reachable_trans hup hpvOriginal)⟩

/-- Root ranks need not be monotone in reachability. The exact-rank
ancestor can still be chosen inside the original ancestor cone. -/
theorem rank_cut_exists_avoidance {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u v : V} (hsu : Reachable T.G s u) (hv : (s,v) ∈ T.important)
    (R : ℕ) (hgap : T.distance H s u + R < T.distance H s v)
    (hshort : Reachable T.G u v → T.distance H u v ≤ R) :
    ∃ p, (s,p) ∈ T.important ∧ T.distance H s p = T.distance H s v - R ∧
      Reachable T.G p v ∧ ¬ Reachable T.G u p := by
  obtain ⟨p,hip,hRank,hRoute,hNo⟩ := T.rank_cut_admitted_avoidance hH hsu hv R hgap hshort
  obtain ⟨q,hq⟩ := hRoute
  exact ⟨p,hip,hRank,T.reachable_from_walk_start hH q hq q.end_mem_support,hNo⟩

/-- A source row short only on its important demands suffices. -/
theorem rank_cut_exists_avoidance_of_important {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u v : V} (hsu : Reachable T.G s u) (hv : (s,v) ∈ T.important)
    (R : ℕ) (hgap : T.distance H s u + R < T.distance H s v)
    (hshort : (u,v) ∈ T.important → T.distance H u v ≤ R) :
    ∃ p, (s,p) ∈ T.important ∧ T.distance H s p = T.distance H s v - R ∧
      Reachable T.G p v ∧ ¬ Reachable T.G u p :=
  T.rank_cut_exists_avoidance hH hsu hv R hgap
    (fun huv => hshort (T.important_inherits hv hsu huv))

end GreedyShortcuts.ChainDistance.Context
