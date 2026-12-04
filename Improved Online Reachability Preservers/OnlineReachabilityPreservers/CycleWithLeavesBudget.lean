import OnlineReachabilityPreservers.MixedComponentPhaseSelection

/-! Budgeted masks for a cycle with leaves at one attachment vertex. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

/-- A cycle with pendant vertices attached at its last position. -/
def cycleWithLeaves (n leaves : ℕ) : SimpleGraph (Fin leaves ⊕ Fin (n+3)) where
  Adj
    | .inr x, .inr y => (cycleGraph (n+3)).Adj x y
    | .inl _, .inr y => y.val+1 = n+3
    | .inr x, .inl _ => x.val+1 = n+3
    | .inl _, .inl _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact h
    · exact SimpleGraph.Adj.ne h rfl⟩

private theorem split_cycle_length (n : ℕ) :
    ∃ q r : ℕ, r ≤ 2 ∧ n+3 = 3*q+2*r := by
  let s := n+3
  have lower : 3 ≤ s := by omega
  by_cases first : s%3=0
  · exact ⟨s/3,0,by omega,by omega⟩
  by_cases second : s%3=2
  · exact ⟨s/3,1,by omega,by omega⟩
  · exact ⟨s/3-1,2,by omega,by omega⟩

/-- A cycle with one or more leaves at the same vertex has a fixed selection with enough surplus
to cover every retained edge. Blocks of three keep two consecutive
vertices. A terminal block of size zero, two or four keeps alternate
vertices, leaving the attachment position unselected. -/
theorem cycleWithLeaves_exists_budgeted_mask (n leaves : ℕ) (positive : 0 < leaves) :
    ∃ kept : Finset (Fin leaves ⊕ Fin (n+3)),
      HasAtMostOneNeighbor (cycleWithLeaves n leaves).Adj kept ∧
      6*Fintype.card (Fin leaves ⊕ Fin (n+3))+(occupiedMaskEndpoints (cycleWithLeaves n leaves) kept).card ≤
        10*kept.card := by
  obtain ⟨q,r,short,exactLength⟩ := split_cycle_length n
  let s := n+3
  have length : s = 3*q+2*r := exactLength
  let start (a : Fin (2*q)) : Fin s := ⟨3*(a.val/2)+a.val%2,by
    have lt := a.isLt
    omega⟩
  let finish (a : Fin r) : Fin s := ⟨3*q+2*a.val,by
    have lt := a.isLt
    omega⟩
  let pairs := univ.image start
  let singles := univ.image finish
  have fromPairs {x : Fin s} (on : x ∈ pairs) :
      x.val < 3*q ∧ x.val%3 ≠ 2 ∧ x.val+1 < s := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp on
    have lt := a.isLt
    change 3*(a.val/2)+a.val%2 < 3*q ∧ (3*(a.val/2)+a.val%2)%3 ≠ 2 ∧
      3*(a.val/2)+a.val%2+1 < s
    omega
  have fromSingles {x : Fin s} (on : x ∈ singles) :
      3*q ≤ x.val ∧ (x.val-3*q)%2 = 0 ∧ x.val+1 < s := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp on
    have lt := a.isLt
    change 3*q ≤ 3*q+2*a.val ∧ (3*q+2*a.val-3*q)%2 = 0 ∧ 3*q+2*a.val+1 < s
    omega
  let selected := pairs ∪ singles
  let tips : Finset (Fin leaves ⊕ Fin s) := univ.image Sum.inl
  let kept := tips ∪ selected.image Sum.inr
  have valid {x : Fin s} (on : Sum.inr x ∈ kept) : x ∈ selected := by
    simpa [kept,tips] using on
  have absentLast {x : Fin s} (on : x ∈ selected) : x.val+1 < s := by
    rcases mem_union.mp on with pair | single
    · exact (fromPairs pair).2.2
    · exact (fromSingles single).2.2
  have localEdge {x y : Fin s} (onX : x ∈ selected) (onY : y ∈ selected)
      (edge : (cycleGraph (n+3)).Adj x y) :
      x ∈ pairs ∧ y ∈ pairs ∧ (x.val+1=y.val ∨ y.val+1=x.val) := by
    have ax := absentLast onX
    have ay := absentLast onY
    have near : x.val+1=y.val ∨ y.val+1=x.val := by
      have close := cycleGraph_adj_positions.mp edge
      change x.val+1<s at ax
      change y.val+1<s at ay
      change x.val+1=y.val ∨ y.val+1=x.val ∨
        (x.val=0 ∧ y.val+1=s) ∨ (y.val=0 ∧ x.val+1=s) at close
      omega
    rcases mem_union.mp onX with pairX | singleX <;> rcases mem_union.mp onY with pairY | singleY
    · exact ⟨pairX,pairY,near⟩
    · have p := fromPairs pairX
      have s := fromSingles singleY
      omega
    · have s := fromSingles singleX
      have p := fromPairs pairY
      omega
    · have sx := fromSingles singleX
      have sy := fromSingles singleY
      omega
  have selectedEdge {x y : Fin leaves ⊕ Fin s} (onX : x ∈ kept) (onY : y ∈ kept)
      (edge : (cycleWithLeaves n leaves).Adj x y) :
      ∃ a ∈ pairs, ∃ b ∈ pairs, x = Sum.inr a ∧ y = Sum.inr b ∧ (a.val+1=b.val ∨ b.val+1=a.val) := by
    cases x with
    | inl x =>
      cases y with
      | inl y => exact edge.elim
      | inr y =>
        have lt := absentLast (valid onY)
        have last : y.val+1=s := edge
        omega
    | inr x =>
      cases y with
      | inl y =>
        have lt := absentLast (valid onX)
        have last : x.val+1=s := edge
        omega
      | inr y =>
        obtain ⟨startOn,endOn,near⟩ := localEdge (valid onX) (valid onY) edge
        exact ⟨x,startOn,y,endOn,rfl,rfl,near⟩
  have safe : HasAtMostOneNeighbor (cycleWithLeaves n leaves).Adj kept := by
    intro x y z xOn yOn zOn xy xz
    obtain ⟨a,aOn,b,bOn,rfl,rfl,ab⟩ := selectedEdge xOn yOn (xy.elim id SimpleGraph.Adj.symm)
    obtain ⟨d,_,e,eOn,same,rfl,de⟩ := selectedEdge xOn zOn (xz.elim id SimpleGraph.Adj.symm)
    have samePos : d = a := (Sum.inr.inj same).symm
    subst d
    have aResidue := (fromPairs aOn).2.1
    have bResidue := (fromPairs bOn).2.1
    have eResidue := (fromPairs eOn).2.1
    exact congrArg Sum.inr (Fin.ext (by omega))
  have pairCard : pairs.card = 2*q := by
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro a b eq
    have vals : 3*(a.val/2)+a.val%2 = 3*(b.val/2)+b.val%2 := congrArg (Fin.val (n := s)) eq
    exact Fin.ext (by omega)
  have singleCard : singles.card = r := by
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro a b eq
    have vals : 3*q+2*a.val = 3*q+2*b.val := congrArg (Fin.val (n := s)) eq
    exact Fin.ext (by omega)
  have disjoint : Disjoint pairs singles := Finset.disjoint_left.mpr fun _ onA onB => by
    have inside := (fromPairs onA).1
    have outside := (fromSingles onB).1
    omega
  have maskDisjoint : Disjoint tips (selected.image Sum.inr) := by
    refine Finset.disjoint_left.mpr ?_
    intro x onLeft onRight
    obtain ⟨j,_,rfl⟩ := mem_image.mp onLeft
    simp at onRight
  have maskCard : kept.card = 2*q+r+leaves := by
    change (tips ∪ selected.image Sum.inr).card = _
    rw [card_union_of_disjoint maskDisjoint,card_image_of_injective _ Sum.inr_injective,
      card_union_of_disjoint disjoint,pairCard,singleCard]
    have tipCard : tips.card = leaves := by
      rw [card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_fin]
    omega
  have occupied : (occupiedMaskEndpoints (cycleWithLeaves n leaves) kept).card ≤ 2*q := by
    have contain : occupiedMaskEndpoints (cycleWithLeaves n leaves) kept ⊆ pairs.image Sum.inr := by
      intro x present
      obtain ⟨on, y, other, edge⟩ := mem_filter.mp present
      obtain ⟨a,aOn,_,_,rfl,_,_⟩ := selectedEdge on other edge
      exact mem_image.mpr ⟨a,aOn,rfl⟩
    exact (card_le_card contain).trans
      (by rw [card_image_of_injective _ Sum.inr_injective,pairCard])
  refine ⟨kept,safe,?_⟩
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,maskCard]
  change 6*(leaves+s)+(occupiedMaskEndpoints (cycleWithLeaves n leaves) kept).card ≤ 10*(2*q+r+leaves)
  omega

/-- A budgeted mask is preserved by an adjacency-preserving bijection
from a coordinate graph onto the support of a connected component. -/
theorem budgetedFixedMask_of_component_coordinates {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {c : G.ConnectedComponent}
    (position : W ≃ ↥c.supp)
    (adjacency : ∀ a b, G.Adj (position a).val (position b).val ↔ H.Adj a b)
    (mask : Finset W) (safe : HasAtMostOneNeighbor H.Adj mask)
    (budget : 6*Fintype.card W+(occupiedMaskEndpoints H mask).card ≤ 10*mask.card) :
    Nonempty (BudgetedFixedComponentMask c) := by
  let emb : W ↪ V := position.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let kept := mask.map emb
  have degreeOne : HasAtMostOneNeighbor G.Adj kept := by
    intro x y z xOn yOn zOn xy xz
    obtain ⟨a,aOn,rfl⟩ := mem_map.mp xOn
    obtain ⟨b,bOn,rfl⟩ := mem_map.mp yOn
    obtain ⟨d,dOn,rfl⟩ := mem_map.mp zOn
    have link {e f : W} (edge : G.Adj (emb e) (emb f)) : H.Adj e f := (adjacency e f).mp edge
    exact congrArg emb (safe aOn bOn dOn (xy.imp link link) (xz.imp link link))
  have active : occupiedMaskEndpoints G kept = (occupiedMaskEndpoints H mask).map emb := by
    ext x
    constructor
    · intro on
      obtain ⟨xOn,y,yOn,edge⟩ := mem_filter.mp on
      obtain ⟨a,aOn,rfl⟩ := mem_map.mp xOn
      obtain ⟨b,bOn,rfl⟩ := mem_map.mp yOn
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨aOn,b,bOn,(adjacency a b).mp edge⟩,rfl⟩
    · intro on
      obtain ⟨a,aHit,rfl⟩ := mem_map.mp on
      obtain ⟨aOn,b,bOn,edge⟩ := mem_filter.mp aHit
      exact mem_filter.mpr ⟨mem_map.mpr ⟨a,aOn,rfl⟩,emb b,mem_map.mpr ⟨b,bOn,rfl⟩,
        (adjacency a b).mpr edge⟩
  have size : phaseComponentSize c = Fintype.card W := by
    rw [Fintype.card_congr position,phaseComponentSize,Fintype.card_of_subtype]
    intro x
    simp
  refine ⟨⟨kept,?_,degreeOne,?_⟩⟩
  · intro x on
    obtain ⟨a,_,rfl⟩ := mem_map.mp on
    exact (position a).property
  · rw [size,active,card_map,show kept.card = mask.card from card_map _]
    exact budget

/-- A residual component that is a cycle with one or more leaves at a
single attachment vertex supplies a budgeted fixed mask. -/
theorem budgetedFixedMask_of_cycleWithLeaves {V : Type*} [Fintype V]
    {G : SimpleGraph V} {c : G.ConnectedComponent} (n leaves : ℕ) (positive : 0 < leaves)
    (position : (Fin leaves ⊕ Fin (n+3)) ≃ ↥c.supp)
    (adjacency : ∀ a b, G.Adj (position a).val (position b).val ↔ (cycleWithLeaves n leaves).Adj a b) :
    Nonempty (BudgetedFixedComponentMask c) := by
  obtain ⟨mask,safe,budget⟩ := cycleWithLeaves_exists_budgeted_mask n leaves positive
  exact budgetedFixedMask_of_component_coordinates position adjacency mask safe budget

end OnlineReachabilityPreservers
