import GreedyShortcuts.ChainFixedRootSuffix
import GreedyShortcuts.ChainMarginalLocality
import GreedyShortcuts.ChainPhaseRecharge

/-! For a single original source and terminal, the excess cost of going
through a waypoint accounts exactly for changes to its prefix and suffix.
The suffix is minimized under the same filter as the prefix. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths ChainFirst CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- The price of a route through a waypoint counts the waypoint's label
once, including when the waypoint is uncovered. -/
theorem distance_add_waypoint_label_le {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s w t : V} (hsw : Reachable T.G s w) (q : DWalk w t) (hq : Allowed (T.graph H s) q) :
    T.distance H s t + (label T.chains w).toFinset.card ≤ T.distance H s w + T.count q := by
  obtain ⟨p,hp,hpMin⟩ := T.distance_spec H hsw
  have hJoined := (allowed_append _ p q).mpr ⟨hp,hq⟩
  have hst := T.reachable_from_walk_start hH (p.append q) hJoined (p.append q).end_mem_support
  have hdist := T.distance_le_walk H hst (p.append q) hJoined
  have hcost := T.count_append_exact hH p q hJoined
  omega

/-- Excess above the terminal minimum for the route through `w`, with the
cost of the supplied fixed-root suffix `q`. -/
noncomputable def fixedRootSlack (H : Finset (V × V)) (s : V) {w t : V} (q : DWalk w t) : ℕ :=
  T.distance H s w + T.count q - (T.distance H s t + (label T.chains w).toFinset.card)

/-- Zero excess characterizes occurrence on some old minimum, with no
restriction on how ties between shortest paths were resolved. -/
theorem fixed_root_slack_eq_zero_iff {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s w t : V} (hsw : Reachable T.G s w) (q : DWalk w t)
    (hq : T.FixedRootSuffixMinimum H s q) :
    T.fixedRootSlack H s q = 0 ↔ ∃ (p : DWalk s w) (r : DWalk w t),
      Allowed (T.graph H s) (p.append r) ∧ T.count (p.append r) = T.distance H s t := by
  have hLower := T.distance_add_waypoint_label_le hH hsw q hq.1
  constructor
  · intro hZero
    obtain ⟨p,hp,hpMin⟩ := T.distance_spec H hsw
    have hJoined := (allowed_append _ p q).mpr ⟨hp,hq.1⟩
    have hCount := T.count_append_exact hH p q hJoined
    unfold fixedRootSlack at hZero
    exact ⟨p,q,hJoined,by omega⟩
  · rintro ⟨p,r,hJoined,hMin⟩
    have hr := ((allowed_append _ p r).mp hJoined).2
    have hSuffix := hq.2 r hr
    have hPrefix := T.minimum_prefix hH p r hJoined hMin
    have hCount := T.count_append_exact hH p r hJoined
    unfold fixedRootSlack
    omega

/-- The sum of the prefix saving, the suffix saving and the remaining
excess equals the old excess plus the actual terminal saving. -/
theorem fixed_root_slack_balance {H J : Finset (V × V)} (hHJ : H ⊆ J)
    (hJ : J ⊆ candidates T.G) {s w t : V} (hsw : Reachable T.G s w) (p q : DWalk w t)
    (hp : T.FixedRootSuffixMinimum H s p) (hq : T.FixedRootSuffixMinimum J s q) :
    (T.distance H s w - T.distance J s w) + (T.count p - T.count q) + T.fixedRootSlack J s q =
      T.fixedRootSlack H s p + (T.distance H s t - T.distance J s t) := by
  have hOld := T.distance_add_waypoint_label_le (hHJ.trans hJ) hsw p hp.1
  have hNew := T.distance_add_waypoint_label_le hJ hsw q hq.1
  have hPrefix : T.distance J s w ≤ T.distance H s w := T.distance_antitone s w hHJ
  have hSuffix := hq.2 p (allowed_mono (T.graph_mono hHJ s) hp.1)
  have hTerminal : T.distance J s t ≤ T.distance H s t := T.distance_antitone s t hHJ
  unfold fixedRootSlack
  omega

/-- With a fixed terminal price, each waypoint on an old source-filtered
minimum keeps both of its prices. This applies to every old minimum. -/
theorem fixed_root_waypoint_frozen {H J : Finset (V × V)} (hHJ : H ⊆ J)
    (hJ : J ⊆ candidates T.G) {s w t : V} (hsw : Reachable T.G s w) (p q : DWalk w t)
    (hp : T.FixedRootSuffixMinimum H s p) (hq : T.FixedRootSuffixMinimum J s q)
    (hOptimal : T.fixedRootSlack H s p = 0) (hTerminal : T.distance J s t = T.distance H s t) :
    T.distance J s w = T.distance H s w ∧ T.count q = T.count p := by
  have hBalance := T.fixed_root_slack_balance hHJ hJ hsw p q hp hq
  have hPrefix : T.distance J s w ≤ T.distance H s w := T.distance_antitone s w hHJ
  have hSuffix := hq.2 p (allowed_mono (T.graph_mono hHJ s) hp.1)
  exact ⟨by omega,by omega⟩

/-- A finite set of distinct important waypoints has a joint bound on its
actual prefix payments and its fixed-root suffix payments. No prefix
payment belongs to two different waypoints. -/
theorem fixed_root_slack_sum_budget {H J : Finset (V × V)} (hHJ : H ⊆ J)
    (hJ : J ⊆ candidates T.G) {s t : V} (W : Finset V)
    (hW : ∀ w ∈ W, (s,w) ∈ T.important) (p q : ∀ w : W, DWalk w.val t)
    (hp : ∀ w : W, T.FixedRootSuffixMinimum H s (p w))
    (hq : ∀ w : W, T.FixedRootSuffixMinimum J s (q w)) :
    (∑ w ∈ W.attach, ((T.distance H s w.val - T.distance J s w.val) +
      (T.count (p w) - T.count (q w)))) ≤
      (∑ w ∈ W.attach, T.fixedRootSlack H s (p w)) +
        W.card * (T.distance H s t - T.distance J s t) := by
  rw [← Finset.card_attach, ← Nat.nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  have hBalance := T.fixed_root_slack_balance hHJ hJ (T.important_spec (hW w w.property)).1
    (p w) (q w) (hp w) (hq w)
  omega

/-- The untruncated prefix part of that budget counts physical deletion
cells, one per original demand and threshold. -/
theorem fixed_root_prefix_deletion_cells_card {H J : Finset (V × V)} (s : V) (W : Finset V) (L : ℕ)
    (hW : ∀ w ∈ W, (s,w) ∈ T.important) (hCap : ∀ w ∈ W, T.distance H s w ≤ L) :
    (((T.thresholds H L \ T.thresholds J L).filter
      (fun cell => cell.1.1 = s ∧ cell.1.2 ∈ W))).card =
      ∑ w ∈ W, (T.distance H s w - T.distance J s w) := by
  classical
  let cells (w : V) := (Finset.Ico (T.distance J s w) (T.distance H s w)).image
    (fun j => ((s,w), j))
  have hMem (a w : V) (j : ℕ) : ((a,w),j) ∈ T.thresholds H L \ T.thresholds J L ↔
      (a,w) ∈ T.important ∧ j < L ∧ T.distance J a w ≤ j ∧ j < T.distance H a w := by
    simp [thresholds,not_lt]
    tauto
  have hCells : (T.thresholds H L \ T.thresholds J L).filter
      (fun cell => cell.1.1 = s ∧ cell.1.2 ∈ W) = W.biUnion cells := by
    ext cell
    rcases cell with ⟨⟨a,w⟩,j⟩
    simp only [Finset.mem_filter,Finset.mem_biUnion,cells,Finset.mem_image,Finset.mem_Ico,
      Prod.mk.injEq,hMem]
    constructor
    · rintro ⟨⟨_,_,hNew,hOld⟩,rfl,hw⟩
      exact ⟨w,hw,j,⟨hNew,hOld⟩,⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨v,hv,k,⟨hNew,hOld⟩,⟨hs,hw⟩,hk⟩
      subst a
      subst w
      subst j
      exact ⟨⟨hW v hv,hOld.trans_le (hCap v hv),hNew,hOld⟩,rfl,hv⟩
  have hDis : (W : Set V).PairwiseDisjoint cells := by
    intro u _ v _ hNe
    apply Finset.disjoint_left.mpr
    intro cell hu hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k,_,hEq⟩ := Finset.mem_image.mp hv
    exact hNe ((Prod.mk.inj (Prod.mk.inj hEq).1).2.symm)
  rw [hCells,Finset.card_biUnion hDis]
  apply Finset.sum_congr rfl
  intro w _
  simp [cells,Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),Nat.card_Ico]

theorem fixed_root_prefix_deletion_cells_le {H J : Finset (V × V)} (hHJ : H ⊆ J)
    (hJ : J ⊆ candidates T.G) {s t : V} (W : Finset V) (L : ℕ)
    (hW : ∀ w ∈ W, (s,w) ∈ T.important) (hCap : ∀ w ∈ W, T.distance H s w ≤ L)
    (p q : ∀ w : W, DWalk w.val t) (hp : ∀ w : W, T.FixedRootSuffixMinimum H s (p w))
    (hq : ∀ w : W, T.FixedRootSuffixMinimum J s (q w)) :
    (((T.thresholds H L \ T.thresholds J L).filter
      (fun cell => cell.1.1 = s ∧ cell.1.2 ∈ W))).card ≤
      (∑ w ∈ W.attach, T.fixedRootSlack H s (p w)) +
        W.card * (T.distance H s t - T.distance J s t) := by
  rw [T.fixed_root_prefix_deletion_cells_card s W L hW hCap, ← Finset.sum_attach]
  apply le_trans _ (T.fixed_root_slack_sum_budget hHJ hJ W hW p q hp hq)
  exact Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _

end GreedyShortcuts.ChainDistance.Context
