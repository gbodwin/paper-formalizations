import OnlineReachabilityPreservers.FullSevenHeavyCleaning
import OnlineReachabilityPreservers.FullSevenForcedErasure

/-! Cover the remaining open triangles by several linear subfamilies. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {J : Type*}

/-- Test centers before the preliminary erasure. Each surviving open
triangle needs all three comparisons on one sheet, which can depend on it. -/
def OpenTriangleCover (rows : Fin p → List (Fin n)) (initial : Finset (Fin p × Fin n))
    (sheet : J → Fin p → List (Fin n)) : Prop :=
  let kept := erasePieceIncidences rows initial
  ∀ ⦃P Q T x y z⦄, P ≠ Q → P ≠ T → Q ≠ T →
    Before kept P x y → Before kept Q y z → Before kept T z x →
    z ∉ rows P → x ∉ rows Q → y ∉ rows T →
    ∃ j, Before (sheet j) P x y ∧ Before (sheet j) Q y z ∧ Before (sheet j) T z x

variable [Fintype J]

theorem fullSeven_open_cover_erasure (rows : Fin p → List (Fin n))
    (initial : Finset (Fin p × Fin n)) (sheet : J → Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 7)
    (sub : ∀ j i, (sheet j i).Sublist (rows i))
    (unique : ∀ j, ∀ ⦃i k x y⦄, i ≠ k → x ∈ sheet j i → x ∈ sheet j k →
      y ∈ sheet j i → y ∈ sheet j k → x = y)
    (cover : OpenTriangleCover rows initial sheet) (hn : 0 < n) :
    ∃ del, OriginalCenter rows (erasePieceIncidences rows del) ∧
      3*del.card ≤ 3*initial.card + ∑ j, ∑ i, (sheet j i).length := by
  classical
  have nd (j : J) (i) := (sub j i).nodup (ss i)
  have ok (j : J) : BridgeFree (Before (sheet j)) 7 :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := sheet j) (k := 7) (half := false)
      ss (sub j) free
  choose D safe cost using fun j => fullSeven_third_erasure (sheet j) hn (nd j) (unique j) (ok j)
  let E (j : J) := pieceIncidences (sheet j) univ ∩ D j
  let del := initial ∪ univ.biUnion E
  refine ⟨del,?_,?_⟩
  · intro P Q T x y z pq pt qt xy yz zx
    by_contra! bad
    have orig {i u v} (h : Before (erasePieceIncidences rows del) i u v) :=
      (before_erase_iff_surviving_endpoints (pieces := rows) (deleted := del) (ss i)).mp h
    have early {i u v} (h : Before (erasePieceIncidences rows del) i u v) :
        Before (erasePieceIncidences rows initial) i u v :=
      (before_erase_iff_surviving_endpoints (ss i)).mpr ⟨(orig h).1,
        fun e => (orig h).2.1 (mem_union_left _ e),fun e => (orig h).2.2 (mem_union_left _ e)⟩
    obtain ⟨j,a,b,c⟩ := cover pq pt qt (early xy) (early yz) (early zx) bad.1 bad.2.1 bad.2.2
    have inc {e} (h : e ∈ E j) : e ∈ del :=
      mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
    have step {i u v} (h : Before (erasePieceIncidences rows del) i u v)
        (k : Before (sheet j) i u v) : Before (erasePieceIncidences (sheet j) (D j)) i u v := by
      refine (before_erase_iff_surviving_endpoints (nd j i)).mpr ⟨k,?_,?_⟩
      · exact fun e => (orig h).2.1 (inc (mem_inter.mpr
          ⟨mem_pieceIncidences.mpr ⟨mem_univ _,k.1⟩,e⟩))
      exact fun e => (orig h).2.2 (inc (mem_inter.mpr
        ⟨mem_pieceIncidences.mpr ⟨mem_univ _,k.2.1⟩,e⟩))
    exact safe j (step xy a) (step yz b) (step zx c)
  have h : del.card ≤ initial.card + ∑ j, (E j).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  refine (Nat.mul_le_mul_left 3 h).trans ?_
  rw [mul_add,mul_sum]
  exact Nat.add_le_add_left (sum_le_sum fun j _ => cost j) _

/-- A unit of mass in a linear subfamily costs one third as much as a
direct deletion. Count overlaps with multiplicity in the budget. -/
theorem regularization_list_frozen_full_seven_of_open_cover (rows : Fin p → List (Fin n))
    (initial : Finset (Fin p × Fin n)) (sheet : J → Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 7)
    (sub : ∀ j i, (sheet j i).Sublist (rows i))
    (unique : ∀ j, ∀ ⦃i k x y⦄, i ≠ k → x ∈ sheet j i → x ∈ sheet j k →
      y ∈ sheet j i → y ∈ sheet j k → x = y)
    (cover : OpenTriangleCover rows initial sheet)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (budget : 15*initial.card + 5*(∑ j, ∑ i, (sheet j i).length) ≤ 6*(∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 7 ∧
      M ≤ 48*(∑ i, (out i).length) ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out := by
  obtain ⟨del,center,cost⟩ :=
    fullSeven_open_cover_erasure rows initial sheet ss free sub unique cover hn
  have h : (pieceIncidences rows univ ∩ del).card ≤ del.card := card_le_card inter_subset_right
  exact regularization_list_frozen_full_seven_of_two_fifths_erasure rows ss free del center
    hn hp dense long (by omega)

/-- A unit of mass in a linear subfamily costs one third as much as a
direct deletion. Count overlaps with multiplicity in the budget. -/
theorem regularization_literal_frozen_full_seven_of_open_cover (rows : Fin p → List (Fin n))
    (initial : Finset (Fin p × Fin n)) (sheet : J → Fin p → List (Fin n))
    (distinct : Function.Injective rows) (nonempty : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 7)
    (sub : ∀ j i, (sheet j i).Sublist (rows i))
    (unique : ∀ j, ∀ ⦃i k x y⦄, i ≠ k → x ∈ sheet j i → x ∈ sheet j k →
      y ∈ sheet j i → y ∈ sheet j k → x = y)
    (cover : OpenTriangleCover rows initial sheet)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (budget : 15*initial.card + 5*(∑ j, ∑ i, (sheet j i).length) ≤ 6*(∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 7 ∧
      M ≤ 48*(∑ i, (out i).length) ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 48)
    rows distinct nonempty ss free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_open_cover rows initial sheet ss free sub
        unique cover hn hp dense long budget

end OnlineReachabilityPreservers
