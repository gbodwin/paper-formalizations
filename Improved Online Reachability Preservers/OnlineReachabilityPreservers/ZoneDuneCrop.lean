import OnlineReachabilityPreservers.ZoneDuneRich
import OnlineReachabilityPreservers.ZoneDuneGroups

/-! Deleting selected rows and uncovered vertices costs at most their combined original weights. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}

theorem crop {r : ℕ} [NeZero r] (ss : ∀ i, (rows i).Nodup)
    (H : Finset (Fin n)) (inside : ∀ i, ∀ v ∈ rows i, v ∈ H)
    (f : Fin p → Fin r) (P : Fin n → Prop) [DecidablePred P] :
    ∃ out : Fin p → List (Fin n),
      (∀ i, (out i).Sublist (rows i)) ∧ (∀ i, f i = 0 → out i = []) ∧
      (∀ i, ∀ v ∈ out i, ¬ P v) ∧
      (∑ i, (rows i).length) ≤ (∑ i, (out i).length) +
        ((∑ i, if f i = 0 then (rows i).length else 0) +
          ∑ y ∈ H, if P y then (incident rows y).card else 0) := by
  let mid i := (rows i).filter fun v => decide (¬ P v)
  let out i := if f i = 0 then [] else mid i
  have sub i : (mid i).Sublist (rows i) := List.filter_sublist
  have nd i := (sub i).nodup (ss i)
  have le (i) : (mid i).length ≤ (out i).length +
      (if f i = 0 then (rows i).length else 0) := by
    by_cases h : f i = 0
    · simpa [out,h] using (sub i).length_le
    simp [out,h]
  refine ⟨out,?_,fun i eq => by simp [out,eq],?_,?_⟩
  · intro i
    unfold out
    split
    · exact List.nil_sublist _
    exact sub i
  · intro i v hit
    have m : v ∈ mid i := by
      unfold out at hit
      split at hit <;> simp_all only [List.not_mem_nil]
    exact of_decide_eq_true (List.mem_filter.mp m).2
  have eq : (∑ v ∈ H, (incident rows v).card) = ∑ i, (rows i).length := by
    rw [← total ss]
    refine sum_subset (subset_univ H) ?_
    intro v _ off
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i on =>
      off (inside i v (mem_filter.mp on).2))
  have each (v) (_ : v ∈ H) : (incident rows v).card ≤
      (incident mid v).card + if P v then (incident rows v).card else 0 := by
    by_cases h : P v
    · simp [h]
    have e : incident mid v = incident rows v := by
      ext i
      simp [incident,mid,h]
    simp [e,h]
  have a := sum_le_sum each
  rw [eq,sum_add_distrib] at a
  have b : (∑ v ∈ H, (incident mid v).card) ≤ ∑ i, (mid i).length :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => Nat.zero_le _)).trans_eq
      (total nd)
  have c := sum_le_sum (s := univ) (fun i _ => le i)
  rw [sum_add_distrib] at c
  omega

end OnlineReachabilityPreservers.Detour.Dune
