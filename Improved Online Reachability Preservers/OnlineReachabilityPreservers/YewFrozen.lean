import OnlineReachabilityPreservers.YewTargets

/-! At the starting averages, erasing the covered patterns costs at most six incidences per unit of budget. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {core : Fin p → List (Fin n)} {B : ℕ}

theorem Test.keep (test : Test core B) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (sub : ∀ i, (core i).Sublist (rows i))
    (one : Unique core) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧ Unique kept ∧
      HalfSixIntervalTrianglesSafe kept ∧
      (∑ i, (core i).length) ≤ (∑ i, (kept i).length) + 6*B := by
  have nd (i) := (sub i).nodup (ss i)
  have ok : HalfBridgeFree (Before core) 6 :=
    localOrderAdmissible_of_sublist (half := true) (k := 6) ss sub free
  obtain ⟨E,size,hit⟩ := test.repair one (fun {_} le => ok (by omega))
  have part := erasePieceIncidences_sublist core E
  refine ⟨erasePieceIncidences core E,fun i => (part i).trans (sub i),
    fun {i j _ _} ij a b c d => one ij ((part i).subset a) ((part j).subset b)
      ((part i).subset c) ((part j).subset d),
    (halfSixIntervalTriangleIncidenceCover_iff_erase core nd E).mp hit,?_⟩
  rw [← erasePieceIncidences_mass_add_loss nd univ E]
  exact Nat.add_le_add_left ((card_le_card inter_subset_right).trans size) _

def Fits (rows core : Fin p → List (Fin n)) (B : ℕ) : Prop :=
  13*(∑ i, (rows i).length) + 144*B ≤ 24*(∑ i, (core i).length)

theorem frozen (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (sub : ∀ i, (core i).Sublist (rows i)) (one : Unique core)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (paid : Fits rows core B) (test : Test core B) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨kept,part,unique,safe,mass⟩ := test.keep ss free sub one
  unfold Fits at paid
  exact regularization_list_frozen_half_six_of_interval_repair_support rows kept ss free part
    (fun {_ _ _ _} h => unique h) safe hn hp dense long (Or.inl (by omega))

theorem frozen_literal (ext : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (sub : ∀ i, (core i).Sublist (rows i)) (one : Unique core)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (paid : Fits rows core B) (test : Test core B) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := true) (k := 6)
    rows ext ne ss free (by decide) hn hp dense (by decide)
    (fun long => frozen ss free sub one hn hp dense long paid test)

end OnlineReachabilityPreservers.Yew
