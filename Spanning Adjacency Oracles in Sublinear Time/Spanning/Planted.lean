import Mathlib.Data.Fintype.Prod
import Spanning.Lower
import Spanning.Cuts
import Mathlib.Data.Finset.Powerset

/-! Printed pp. 12–13. Two cliques, one bridge. These are sample spaces
for the two uniform choices. No random list ordering is imposed. -/
namespace Spanning.Lower
open Finset
variable {n p : ℕ}

def partitions (r : ℕ) := (univ : Finset (Vertex (2*r))).powersetCard r
def pairs (S : Finset (Vertex n)) := S ×ˢ (univ \ S)
def side (S : Finset (Vertex n)) (x : Vertex n) := decide (x ∈ S)

theorem balanced {r : ℕ} {S : Finset (Vertex (2*r))} (h : S ∈ partitions r) :
    S.card = r ∧ (univ \ S).card = r ∧ (pairs S).card = r*r := by
  have hs := (mem_powersetCard.mp h).2
  have h' : (univ \ S).card = r := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hs,Fintype.card_fin]
    omega
  exact ⟨hs,h',by rw [pairs,card_product,hs,h']⟩

theorem partition_live (r : ℕ) : (partitions r).Nonempty := by
  rw [partitions,powersetCard_nonempty,card_univ,Fintype.card_fin]
  omega

def joined (S : Finset (Vertex n)) (e : Vertex n × Vertex n) : Graph (Vertex n) :=
  univ.filter fun f => f.1 < f.2 ∧
    (side S f.1 = side S f.2 ∨ f = key e.1 e.2)

theorem joined_simple (S : Finset (Vertex n)) (e : Vertex n × Vertex n) :
    Simple (joined S e) := fun _ h => (mem_filter.mp h).2.1

variable {S : Finset (Vertex n)} {e : Vertex n × Vertex n}

theorem only_bridge (h : e ∈ pairs S) :
    cross (joined S e) (side S) = {key e.1 e.2} := by
  obtain ⟨a,b⟩ := mem_product.mp h
  have out := (mem_sdiff.mp b).2
  have ne : e.1 ≠ e.2 := fun eq => out (eq ▸ a)
  have gap : (key e.1 e.2).1 < (key e.1 e.2).2 ∧
      side S (key e.1 e.2).1 ≠ side S (key e.1 e.2).2 := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · simp [key,min_eq_left lt.le,max_eq_right lt.le,lt,side,a,out]
    · simp [key,min_eq_right lt.le,max_eq_left lt.le,lt,side,a,out]
  ext f
  rw [mem_singleton,cross,mem_filter,joined,mem_filter]
  constructor
  · exact fun m => m.1.2.2.resolve_left m.2
  · rintro rfl
    exact ⟨⟨mem_univ _,gap.1,.inr rfl⟩,gap.2⟩

theorem accept_bridge {I : Input n} (h : e ∈ pairs S) (input : I.graph = joined S e)
    {T : Program n p 0} {budget : ℕ} (ok : Correct I T budget true) :
    respond I T e.1 e.2 = true := by
  obtain ⟨H,span,_,answers⟩ := ok
  have bridge : cross I.graph (side S) = {key e.1 e.2} := by rw [input,only_bridge h]
  have yes := bridge_required span bridge
  exact (answers e.1 e.2 (fun _ => span.1 yes)).mpr yes

end Spanning.Lower
