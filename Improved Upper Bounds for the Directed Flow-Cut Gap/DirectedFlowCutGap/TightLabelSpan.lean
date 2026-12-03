import DirectedFlowCutGap.LabelledLocalSpan

/-! A compatible label also contains the terminal vertex of each nonempty
restricted path, so its class contributes at most one fewer arcs than vertices. -/
namespace DirectedFlowCutGap.TightLabelSpan

open BinaryFractionalWalkOracle (Adjacency graph)
open RefinedSurplusBlocks (restrict)
open LabelledSurplusDraw (block)
open LabelledLocalSpan (members)

private theorem arc_members {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k)
    (owner : Fin k) (compatible : ∀ ⦃s t⦄, (graph A).Adj s t → label s = label t)
    {s t : Fin n} (edge : (graph (restrict A (block A label owner))).Adj s t) :
    s ∈ members label owner ∧ t ∈ members label owner := by
  change (restrict A (block A label owner))[s.val][t.val] = true at edge
  have present : A[s.val][t.val] = true ∧ (s,t) ∈ block A label owner := by
    simpa only [restrict, Vector.getElem_ofFn, Bool.and_eq_true, decide_eq_true_eq] using edge
  have tail := (Finset.mem_filter.mp present.2).2
  have head := (compatible present.1).symm.trans tail
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,tail⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,head⟩⟩

theorem path_span {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) (owner : Fin k)
    (compatible : ∀ ⦃s t⦄, (graph A).Adj s t → label s = label t)
    {s t : Fin n} (p : SimplePath (graph (restrict A (block A label owner))) s t) :
    p.edgeLength ≤ (members label owner).card - 1 := by
  by_cases nonempty : 0 < p.edgeLength
  · have belongs (i : Fin (p.edgeLength+1)) : p.vertex i ∈ members label owner := by
      by_cases inside : i.val < p.edgeLength
      · let j : Fin p.edgeLength := ⟨i.val,inside⟩
        have atTail : j.castSucc = i := Fin.ext rfl
        rw [← atTail]
        exact (arc_members A label owner compatible (p.adjacent j)).1
      · let j : Fin p.edgeLength := ⟨p.edgeLength-1, by omega⟩
        have atHead : j.succ = i := by
          apply Fin.ext
          dsimp only [Fin.val_succ, j]
          have := i.isLt
          omega
        rw [← atHead]
        exact (arc_members A label owner compatible (p.adjacent j)).2
    let locate (i : Fin (p.edgeLength+1)) : ↥(members label owner) := ⟨p.vertex i,belongs i⟩
    have injective : Function.Injective locate := by
      intro a b h
      exact p.injective (congrArg Subtype.val h)
    have count : p.edgeLength+1 ≤ (members label owner).card := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective locate injective
    omega
  · omega

end DirectedFlowCutGap.TightLabelSpan
