import OnlineReachabilityPreservers.HingeLoops
import OnlineReachabilityPreservers.TangleObstruction

/-! Starting-average regularization for half exclusion via two
independent tests on turns and comparisons in the original lists. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Finset Raffle Tangle SharedBins
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} {rows : Fin p → List (Fin n)}

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (plan : 8*max n p < mass rows → Vertices rows k ∧ Paths rows k) :
    Result n p k (mass rows) := by
  rcases le_or_gt (mass rows) (8*max n p) with low|big
  · obtain ⟨v,hv,t,ht,out,nd,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free two hn hp dense long low
    refine ⟨v,hv,t,ht,out,nd,allowed.halfFree,?_,upper,caps⟩
    unfold mass
    omega
  obtain ⟨v,w⟩ := plan big
  exact Hinge.test rows ss free hn hp (by omega) (by omega) v w

theorem census (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (v : 200 * vertexCost rows k ≤ seeds p n * mass rows)
    (w : 200 * pathCost rows k ≤ seeds n p * mass rows) :
    Result n p k (mass rows) :=
  indexed ss free two hn hp dense long (fun _ => ⟨vertices_of_cost rows v,paths_of_cost rows w⟩)

theorem necessary (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (bad : ¬ Result n p k (mass rows)) :
    8*max n p < mass rows ∧ (¬ Vertices rows k ∨ ¬ Paths rows k) ∧
      (seeds p n * mass rows < 200 * vertexCost rows k ∨
       seeds n p * mass rows < 200 * pathCost rows k) := by
  have fail : ¬ (8*max n p < mass rows → Vertices rows k ∧ Paths rows k) :=
    fun h => bad (indexed ss free two hn hp dense long h)
  push Not at fail
  refine ⟨fail.1,?_,?_⟩
  · tauto
  by_contra! h
  exact bad (census ss free two hn hp dense long h.1 h.2)

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (plan : 8*max n p < mass rows → Vertices rows k ∧ Paths rows k) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧
      mass rows ≤ 300*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed (half := true) rows distinct ne ss free two hn hp dense
    (by decide) (fun long => indexed ss free two hn hp dense long plan)

end OnlineReachabilityPreservers.Hinge
