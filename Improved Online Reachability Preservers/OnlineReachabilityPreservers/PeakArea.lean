import OnlineReachabilityPreservers.CragWitness

/-! Count every ordered pair of starts at a reversible common successor.
The pair in the reverse order admits no direct comparison. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.PeakCount
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

def missed (rows : Fin p → List (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ ∀ i, ¬ Before rows i e.1 e.2

theorem clear (one : Unique rows) (free : HalfBridgeFree (Before rows) 6)
    {x y z : Fin n} {a j : Fin p} (h : Crag.Peak rows x y z a j) :
    (y,x) ∈ missed rows := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · change y ≠ x
    rintro rfl
    exact listBefore_ne h.left
      (one h.early.ne h.left.1 h.right.1 h.left.2.1 h.right.2.1)
  change ∀ i, ¬ Before rows i y x
  intro i yx
  have ia : i ≠ a := by
    rintro rfl
    exact listBefore_ne h.right (one h.early.ne yx.1 h.right.1 h.left.2.1 h.right.2.1)
  have ji : j ≠ i := by
    rintro rfl
    exact listBefore_ne h.left (one h.early.ne h.left.1 yx.2.1 h.left.2.1 h.right.2.1)
  exact free (by decide) (threeListBridge ia ji h.early.ne' yx h.left h.right) h.early

abbrev Key (n p : ℕ) := Fin n × Fin p × Fin p
def box (rows : Fin p → List (Fin n)) (k : Key n p) : Finset (Fin n × Fin n) :=
  univ.filter fun e => Crag.Peak rows e.2 e.1 k.1 k.2.1 k.2.2 ∧
    Crag.Reversible rows e.2 k.1 k.2.1 k.2.2

theorem area (one : Unique rows) (free : HalfBridgeFree (Before rows) 6) :
    ∑ k, (box rows k).card ≤ (missed rows).card := by
  have top {e : Fin n × Fin n} {k : Key n p} (h : e ∈ box rows k) :
      Crag.Top rows e.2 e.1 k.1 k.2.1 k.2.2 := by
    obtain ⟨_,peak,rev⟩ := mem_filter.mp h
    exact ⟨peak,fun _ _ _ q => Crag.greatest one free peak q rev⟩
  have apart : Set.PairwiseDisjoint (↑(univ : Finset (Key n p))) (box rows) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro e a b
    obtain ⟨h,g,f⟩ := Crag.unique one (top a) (top b)
    exact ne (Prod.ext f (Prod.ext g h))
  rw [← card_biUnion apart]
  apply card_le_card
  intro e he
  obtain ⟨k,_,h⟩ := mem_biUnion.mp he
  exact clear one free (top h).1

end OnlineReachabilityPreservers.PeakCount
