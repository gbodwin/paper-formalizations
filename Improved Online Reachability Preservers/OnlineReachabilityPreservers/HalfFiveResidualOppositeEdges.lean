import OnlineReachabilityPreservers.HalfFiveAcyclicRowOppositeCleaning

/-! Unique opposite partner edges for compatible residual row graphs. -/

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

/-- The two rows carry mutually reversed comparisons on this unordered
pair of labels. -/
def OppositeEdgeWitness {V : Type*} [DecidableEq V] {p : ℕ} (rows : Fin p → List V)
    (i j : Fin p) (x y : V) : Prop :=
  (Before rows i x y ∧ Before rows j y x) ∨
    (Before rows j x y ∧ Before rows i y x)

private theorem oppositeEdgeWitness_unique {V : Type*} [DecidableEq V] {p : ℕ}
    {rows : Fin p → List V} (free : HalfBridgeFree (Before rows) 2)
    {i j k : Fin p} {x y : V}
    (ij : OppositeEdgeWitness rows i j x y) (ik : OppositeEdgeWitness rows i k x y) : j = k := by
  by_contra different
  rcases ij with ⟨fwdJ,bwdJ⟩ | ⟨bwdJ,fwdJ⟩ <;>
    rcases ik with ⟨fwdK,bwdK⟩ | ⟨bwdK,fwdK⟩
  · exact no_parallel_list_steps free (by decide) different bwdJ bwdK
  · exact lt_asymm fwdJ.2.2 fwdK.2.2
  · exact lt_asymm fwdJ.2.2 fwdK.2.2
  · exact no_parallel_list_steps free (by decide) different bwdJ bwdK

/-- Every unmarked edge is paired with the same edge on exactly one other
row. The mate has both labels unmarked, and pairing back recovers the
original row by uniqueness. -/
theorem unmarkedRowOppositeGraph_unique_reciprocal_edge {V : Type*} [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (mate : Fin p → V → Option (Fin p))
    (free : HalfBridgeFree (Before rows) 2) (matched : MarkedOppositeCohorts rows mate)
    {i : Fin p} {x y : V} (edge : (unmarkedRowOppositeGraph rows mate i).Adj x y) :
    ∃! j, j ≠ i ∧ OppositeEdgeWitness rows i j x y ∧
      (unmarkedRowOppositeGraph rows mate j).Adj x y := by
  obtain ⟨⟨j,h⟩,noneX,noneY⟩ := edge
  refine ⟨j,?_,?_⟩
  · rcases h with ⟨first,second⟩ | ⟨first,second⟩
    · have separate : j ≠ i := fun eq => lt_asymm first.2.2 (eq ▸ second.2.2)
      rcases matched first second with ⟨_,_,jx,jy⟩ | ⟨mark,_,_,_⟩
      · exact ⟨separate,Or.inl ⟨first,second⟩,⟨i,Or.inr ⟨first,second⟩⟩,jx,jy⟩
      · rw [mark] at noneX
        contradiction
    · have separate : j ≠ i := fun eq => lt_asymm second.2.2 (eq ▸ first.2.2)
      rcases matched second first with ⟨_,_,jy,jx⟩ | ⟨_,mark,_,_⟩
      · exact ⟨separate,Or.inr ⟨first,second⟩,⟨i,Or.inl ⟨first,second⟩⟩,jx,jy⟩
      · rw [mark] at noneX
        contradiction
  · intro k property
    exact oppositeEdgeWitness_unique free property.2.1 h

end OnlineReachabilityPreservers
