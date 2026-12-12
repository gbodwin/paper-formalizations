import OnlineReachabilityPreservers.SpliceFrozen
import OnlineReachabilityPreservers.SpliceBudget

/-! The vertex split may introduce half bridges if a small deletion repairs them. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ}

def Repairable (rows : Fin p → List (Fin n)) (h : ℕ) : Prop :=
  let M := ∑ i, (rows i).length
  let copies := splitListVertices rows (4*M/n)
  ∃ kept, (∀ i, List.Sublist (kept i) (copies i)) ∧ HalfBridgeFree (Before kept) (h+4) ∧
    9*M ≤ 10*∑ i, (kept i).length

theorem regularization_list_frozen_half_fourth_power_after_repair (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (dense : 100*n*(h+1) ≤ ∑ i, (rows i).length) (long : 100*p*h ≤ ∑ i, (rows i).length)
    (volume : 800 * (4*h)^4 * 200^3 * n^3 * p^2 ≤ (∑ i, (rows i).length)^4)
    (safe : Repairable rows h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  intro M
  let W := 4*M/n
  let copies := splitListVertices rows W
  have tall := (Nat.le_mul_of_pos_right (100*n) (by omega : 0 < h+1)).trans dense
  have pos : 0 < W := Nat.div_pos (by omega) hn
  have raw := (regularization_list_counts rows ss (D := W) pos Nat.one_pos).1
  rw [Fintype.card_fin] at raw
  change Fintype.card (ListVertexBlockIndex rows W) ≤ n + M/W at raw
  have b : 31*(M/W) ≤ 8*n := room hn (by omega)
  obtain ⟨kept,sub,ok,share⟩ := safe
  have nd i := (sub i).nodup (splitListVertices_simple rows W i (ss i))
  have upper : (∑ i, (kept i).length) ≤ M :=
    sum_le_sum fun i _ => (sub i).length_le.trans (splitListVertices_length rows W i).le
  have degree (v : ListVertexBlockIndex rows W) :
      (occurrences (fun i => (kept i).toFinset) v).card ≤ W := by
    have orig : (occurrences (fun i => (copies i).toFinset) v).card ≤ W := by
      simp only [copies, splitListVertices_toFinset]
      exact splitVertices_degree _ pos _
    refine (card_le_card ?_).trans orig
    intro j hit
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub j).subset
      (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (kept i).toFinset)).mp hit))))
  exact budget kept nd large ok hn hp (show 31*Fintype.card (ListVertexBlockIndex rows W) ≤ 39*n by omega) degree upper share dense long volume

theorem regularization_list_frozen_half_fourth_power_after_repair_distinct (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4)) (hn : 0 < n) (hp : 0 < p)
    (dense : 100*n*(h+1) ≤ ∑ i, (rows i).length) (long : 100*p*h ≤ ∑ i, (rows i).length)
    (volume : 800 * (4*h)^4 * 200^3 * n^3 * p^2 ≤ (∑ i, (rows i).length)^4)
    (safe : Repairable rows h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have tall := (Nat.le_mul_of_pos_right (100*n) (by omega : 0 < h+1)).trans dense
  exact regularization_list_frozen_distinct_of_indexed (half := true) (k := h+4)
    rows distinct ne ss free (by omega) hn hp (by omega) (by decide)
    (fun _ => regularization_list_frozen_half_fourth_power_after_repair rows ss large hn hp dense long volume safe)

end OnlineReachabilityPreservers.Detour.Splice
