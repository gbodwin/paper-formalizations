import OnlineReachabilityPreservers.NarrowBudgetClean
import OnlineReachabilityPreservers.AllSizeLiteralFeasibility

/-! In the region p³ ≤ n², exact maxima over distinct nonempty paths
exist automatically and satisfy the output-average conclusion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NarrowBudget
open Finset Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ}

theorem feasible (room : p^3 ≤ n^2) :
    ∃ rows : Family n p, Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧
      HalfBridgeFree (Before rows) k := by
  have le : p ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    by_cases hp : p = 0
    · simp [hp]
    exact (Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 2 ≤ 3)).trans room
  obtain ⟨rows,d,v,all⟩ := (literal_full_all_feasible_iff (n:=n) (p:=p)).mpr (by omega)
  have ok : BridgeFree (Before rows) k := fun j _ => all j
  exact ⟨rows,d,v,ok.halfFree⟩

theorem maximum (lo : 6 ≤ k) (hi : k ≤ 8) (hn : 0 < n) (hp : 0 < p) (room : p^3 ≤ n^2) :
    ∃ rows : Family n p, Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧
      HalfBridgeFree (Before rows) k ∧
      (∀ other : Family n p, Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) k →
        mass other ≤ mass rows) ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q, Function.Injective out ∧ (∀ i, out i ≠ []) ∧
        (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧
        mass rows ≤ (18*loss k 1)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  obtain ⟨rows,d,path,free,top,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k:=k) true hp (feasible room)
  exact ⟨rows,d,path,free,top,literal lo hi (by decide : 0 < 1) (by simpa using room) hn hp
    rows d path free dense⟩

end OnlineReachabilityPreservers.NarrowBudget
