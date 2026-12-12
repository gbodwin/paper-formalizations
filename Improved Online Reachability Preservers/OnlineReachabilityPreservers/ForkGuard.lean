import OnlineReachabilityPreservers.ForkLoss
import OnlineReachabilityPreservers.DiamondParity
import OnlineReachabilityPreservers.DetourCycles

/-! A crossed parent return has length at most k−5 in the full split test.
The cut forces the reversed comparison to be protected. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem guard (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (large : 2 ≤ h) (safe : Protected rows h) (pos : 0 < W)
    (near : ∀ i x y, y ∈ T i → Locked rows i x y → (rows i).idxOf y < (rows i).idxOf x+W)
    (par : ∀ i x y, x ∈ T i → y ∈ T i → (rows i).idxOf x/W%2 = (rows i).idxOf y/W%2) :
    BridgeFree (Before (marked rows W T)) (h+5) := by
  let J := ListBlockIndex rows W
  let parent (j : J) := j.fst
  let pieces (j : J) := marked rows W T j
  have sub (j : J) : (pieces j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have step {j x y} (s : Before pieces j x y) : Before rows (parent j) x y :=
    listBefore_of_sublist (paths := fun j : J => rows (parent j)) (ss (parent j))
      ((sub j).trans List.filter_sublist) s
  have disj {i j : J} {x} (ne : i ≠ j) (same : parent i = parent j)
      (l : x ∈ pieces i) (r : x ∈ pieces j) : False :=
    splitListPaths_disjoint ne same ((sub i).subset l) ((sub j).subset r)
  refine fullBridgeFree_of_short_parent_returns parent (fun {_ _ _} => step)
    (fun {_ _ _} => disj) ?_ free (by omega)
  intro i j d ne same short v a other inj left right rev chain
  have path := Route.of_fin (rows := rows) v (parent ∘ a) (fun t => step (chain t))
  have lock := safe rev path (List.nodup_ofFn.mpr inj) (by
    intro hit
    obtain ⟨t,ht⟩ := List.mem_ofFn.mp hit
    exact other t ht.symm) (by rw [List.length_ofFn]; omega)
  have hx : v 0 ∈ T (parent i) := (mem_marked.mp left).2.2
  have hy : v (Fin.last d) ∈ T (parent i) := by rw [same]; exact (mem_marked.mp right).2.2
  have eq := parity_close pos rev.2.2 (near _ _ _ hx lock) (par _ _ _ hy hx)
  apply splitListPaths_disjoint ne same _ ((sub j).subset right)
  exact mem_localPathBlock.mpr ⟨rev.1,eq.trans (mem_marked.mp left).2.1⟩

end OnlineReachabilityPreservers.Detour.Fork
