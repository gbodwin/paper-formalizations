import OnlineReachabilityPreservers.FullSevenForcedFrozen
import OnlineReachabilityPreservers.FullSevenCommonCornerCleaning

/-! Only triangles lacking a common corner in the input need to be covered. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

/-- Every directed triangle on three different rows where each row
misses the opposite corner has all six incidences on the sublists. -/
def OpenTriangleSupport (rows core : Fin p → List (Fin n)) : Prop :=
  ∀ ⦃P Q T x y z⦄, P ≠ Q → P ≠ T → Q ≠ T →
    Before rows P x y → Before rows Q y z → Before rows T z x →
    z ∉ rows P → x ∉ rows Q → y ∉ rows T →
    Before core P x y ∧ Before core Q y z ∧ Before core T z x

/-- There is no size constraint on the sublists. Outside these sublists
the rows may share arbitrarily many labels. -/
theorem regularization_list_frozen_full_seven_of_linear_open_triangle_support
    (rows core : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) (sub : ∀ i, (core i).Sublist (rows i))
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ core i → x ∈ core j →
      y ∈ core i → y ∈ core j → x = y)
    (support : OpenTriangleSupport rows core)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 7 ∧
      M ≤ 294*(∑ i, (out i).length) ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out := by
  by_cases big : 6*(∑ i, (rows i).length) ≤ 7*(∑ i, (core i).length)
  · exact regularization_list_frozen_full_seven_of_linear_core rows core ss free sub (@unique)
      hn hp dense long big
  have nd (i) := (sub i).nodup (ss i)
  have ok : BridgeFree (Before core) 7 :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := core) (k := 7) (half := false)
      ss sub free
  obtain ⟨D,safe,cost⟩ := fullSeven_third_erasure core hn nd (@unique) ok
  let del := pieceIncidences core univ ∩ D
  have center : OriginalCenter rows (erasePieceIncidences rows del) := by
    intro P Q T x y z pq pt qt xy yz zx
    by_contra! bad
    have orig {i u v} (h : Before (erasePieceIncidences rows del) i u v) :=
      (before_erase_iff_surviving_endpoints (pieces := rows) (deleted := del) (ss i)).mp h
    obtain ⟨pStep,qStep,tStep⟩ := support pq pt qt (orig xy).1 (orig yz).1 (orig zx).1
      bad.1 bad.2.1 bad.2.2
    have step {i u v} (h : Before (erasePieceIncidences rows del) i u v)
        (k : Before core i u v) : Before (erasePieceIncidences core D) i u v := by
      refine (before_erase_iff_surviving_endpoints (nd i)).mpr ⟨k,?_,?_⟩
      · exact fun e => (orig h).2.1 (mem_inter.mpr
          ⟨mem_pieceIncidences.mpr ⟨mem_univ _,k.1⟩,e⟩)
      exact fun e => (orig h).2.2 (mem_inter.mpr
        ⟨mem_pieceIncidences.mpr ⟨mem_univ _,k.2.1⟩,e⟩)
    exact safe (step xy pStep) (step yz qStep) (step zx tStep)
  have small : 7*(pieceIncidences rows univ ∩ del).card ≤ 2*∑ i, (rows i).length := by
    have bound : (pieceIncidences rows univ ∩ del).card ≤ del.card := card_le_card inter_subset_right
    unfold del at bound ⊢
    omega
  obtain ⟨v,hv,q,hq,out,simple,legal,low,hi,caps⟩ :=
    regularization_list_frozen_full_seven_of_original_center_after_erasure
      rows ss free del center
      hn hp dense long small
  exact ⟨v,hv,q,hq,out,simple,legal,by omega,hi,caps⟩

theorem regularization_literal_frozen_full_seven_of_linear_open_triangle_support
    (rows core : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (nonempty : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) (sub : ∀ i, (core i).Sublist (rows i))
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ core i → x ∈ core j →
      y ∈ core i → y ∈ core j → x = y)
    (support : OpenTriangleSupport rows core)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      BridgeFree (Before out) 7 ∧ M ≤ 294*(∑ i, (out i).length) ∧
      (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 294)
    rows distinct nonempty ss free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_linear_open_triangle_support rows core ss free sub
        (@unique) support hn hp dense long

end OnlineReachabilityPreservers
