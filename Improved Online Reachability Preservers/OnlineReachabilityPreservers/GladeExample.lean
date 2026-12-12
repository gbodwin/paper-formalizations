import OnlineReachabilityPreservers.GladeBudget
import OnlineReachabilityPreservers.RainbowListSearch

/-! Oppositely ordered triples satisfy the new allowance at every cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Glade.Example
open SourceAudit Finset

def rows : Fin 2 → List (Fin 3) := ![[0,1,2],[2,1,0]]

local instance (i : Fin 2) (x y : Fin 3) : Decidable (SourceAudit.BeforeIn rows i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

theorem free (k : ℕ) : BridgeFree (SourceAudit.BeforeIn rows) k := by
  intro d _
  refine isEmpty_bridge_of_rainbowSearch rows ?_ d
  decide +kernel

private def possible (i : Fin 2) := (univ : Finset (Fin 3 × Fin 3)).filter
  fun e => SourceAudit.BeforeIn rows i e.1 e.2

theorem allowed (h : ℕ) : Budget rows h := by
  have size : ∀ i, (possible i).card ≤ (rows i).length := by decide +kernel
  apply of_count
  have upper : (∑ i, (pairs rows h i).card) ≤ ∑ i, (rows i).length := by
    refine sum_le_sum fun i _ => (card_le_card ?_).trans (size i)
    intro e m
    exact mem_filter.mpr ⟨mem_univ _,(mem_pairs.mp m).1⟩
  omega

end OnlineReachabilityPreservers.Detour.Glade.Example
