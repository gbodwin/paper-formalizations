import OnlineReachabilityPreservers.ReturnCorridorLimit
import OnlineReachabilityPreservers.DetourReverse

/-! The three extra checks put the example at the width and cycle
threshold of the attempted extension. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Corridor.Example
open SourceAudit Finset
local notation "Before" => SourceAudit.BeforeIn
local instance decidablePoint (i : I) (x y : V) : Decidable (Before rows i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance
set_option maxRecDepth 16384
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 3000

private theorem short : ∀ (i : I) (x y : V), Before rows i x y →
    rainbowSearch rows 3 (allowed i) y x = false := by
  decide +kernel

theorem no_cycle : NoCycle rows 3 := by
  intro i x y a step r nd off len
  have hit := r.search (labels := allowed i) nd (fun j m =>
    List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true fun eq => off (eq ▸ m)⟩) len
  rw [short i x y step] at hit
  contradiction

theorem parameters :
    (∑ i, (rows i).length) = 32 ∧ (∑ i, (rows i).length) / Fintype.card I = 2 ∧
    (∀ i j, i ≠ j → rows i ≠ rows j) ∧ (∀ i, rows i ≠ []) ∧
    (∀ x, (occurrences (fun i => (rows i).toFinset) x).card = 2) := by
  decide +kernel

private theorem pair : ∀ i j : I, i ≠ j →
    ((rows i).toFinset ∩ (rows j).toFinset).card ≤ 1 := by decide +kernel

theorem unique {i j : I} {x y : V} (ne : i ≠ j) (a : x ∈ rows i) (b : x ∈ rows j)
    (c : y ∈ rows i) (d : y ∈ rows j) : x = y := by
  exact card_le_one.mp (pair i j ne) x
    (mem_inter.mpr ⟨List.mem_toFinset.mpr a,List.mem_toFinset.mpr b⟩) y
    (mem_inter.mpr ⟨List.mem_toFinset.mpr c,List.mem_toFinset.mpr d⟩)

end OnlineReachabilityPreservers.Detour.Corridor.Example
