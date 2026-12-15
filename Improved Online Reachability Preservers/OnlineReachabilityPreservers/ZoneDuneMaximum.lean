import OnlineReachabilityPreservers.ZoneDuneClean
import OnlineReachabilityPreservers.AllSizeLiteralFeasibility
import OnlineReachabilityPreservers.ComparisonEnvelope

/-! The uniform range for the two full maxima, indexed paths and distinct nonempty paths. The half maximum is a separate question. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}

open Comparison

theorem literal (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (large : 2 ≤ h) (room : Region n p) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v), Function.Injective clean ∧
      (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  exact regularization_list_frozen_distinct_of_indexed (half := false) (k := h+5) rows distinct
    (fun i => (valid i).1) (fun i => (valid i).2) free (by omega) hn hp dense (by decide)
    (fun _ => indexed rows (fun i => (valid i).2) free large room hn hp dense)

theorem maximum (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (room : Region n p) :
    ∃ rows : Family n p, Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧
      BridgeFree (Before rows) (h+5) ∧
      (∀ other : Family n p, Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → BridgeFree (Before other) (h+5) →
        mass other ≤ mass rows) ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Family v q, Function.Injective clean ∧
        (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
        mass rows ≤ 64*mass clean ∧ mass clean ≤ mass rows ∧
        frozenListCaps n p (mass rows) clean := by
  have pn : p ≤ n := (Nat.le_mul_of_pos_left p (by decide : 0 < 40000)).trans room.1
  obtain ⟨a,d,v,all⟩ := (literal_full_all_feasible_iff (n:=n) (p:=p)).mpr (by omega)
  have good : BridgeFree (Before a) (h+5) := fun j _ => all j
  obtain ⟨rows,dist,valid,free,top,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k:=h+5) false hp ⟨a,d,v,good⟩
  exact ⟨rows,dist,valid,free,top,literal rows dist valid free large room hn hp dense⟩

theorem indexed_maximum (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (room : Region n p) :
    ∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) (h+5) ∧
      (∀ other : Family n p, (∀ i, (other i).Nodup) → BridgeFree (Before other) (h+5) →
        mass other ≤ mass rows) ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Family v q,
        (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
        mass rows ≤ 64*mass clean ∧ mass clean ≤ mass rows ∧
        frozenListCaps n p (mass rows) clean := by
  obtain ⟨rows,ss,free,top,dense,_⟩ := localOrderExtremal_isDense n p (h+5) false hn hp
  exact ⟨rows,ss,free,top,indexed rows ss free large room hn hp dense⟩

end OnlineReachabilityPreservers.Detour.Dune
