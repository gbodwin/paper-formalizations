import ScatterPositiveSplitRows
import GreedyShortcuts.ChainCoverPackedSolver
import GreedyShortcuts.ChainCoverFlowExtract

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open PriceInput SparseCertificate Transport

/-- Interpret the actual solver's optimum and the positive rows on its
request tape as one instance of the already verified extraction plan. -/
theorem decodedOptimum_extractionPlan {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (ell : ℕ) (values : List ℕ)
    (hOpt : (preparedSplitRequest p ell).ReturnedOptimum values) :
    let n := p.labels.size
    let k := min ell n
    ∃ f : Flow p.graph k k, f.IsMinCost ∧
      ∃ P : Plan (4*n+2) k,
        P.source.val = 0 ∧
        (∀ u : Fin (4*n+2), P.outgoing[u.val] =
          positiveSplitOutgoing u ((preparedSplitRequest p ell).arcs.zip values)) ∧
        ∀ out : Vector (List (Fin (4*n+2))) k, P.Output out →
          ∃ X : Extraction f, ∀ i : Fin k,
            out[i.val].filterMap (compactMark n) = markedVertices (X.family i) := by
  classical
  let n := p.labels.size
  let k := min ell n
  let network := arcs k (List.finRange n) p.edges
  obtain ⟨f,hCost,hTape⟩ := splitRequest_returned_optimum hp ell values hOpt
  change values = network.map (fun a => f.amount a.tail a.head) at hTape
  have hTop (u v : Fin n) (_ : u≠v) (he : p.graph u v) : u<v := hp.forward u v he
  have hEdge (u v : Fin n) : (u,v)∈p.edges ↔ u≠v ∧ p.graph u v :=
    ⟨fun h => ⟨ne_of_lt (hp.forward u v h),h⟩, And.right⟩
  let make (a : Arc (Fin n)) : Row (Fin n) := ⟨a,f.amount a.tail a.head⟩
  let rows := network.map make
  have hMatrix : f.amount = amount rows :=
    (amount_map_arcs f (List.finRange n) p.edges (List.nodup_finRange _) hp.nodup
      List.mem_finRange hEdge).symm
  let P := extractionPlan f rows hMatrix hTop
  let pack (a : Arc (Fin n)) : BoundedArc (4*n+2) :=
    ⟨⟨compactIndex n a.tail,compactIndex n a.head,a.price⟩,a.limit⟩
  have hArc : (preparedSplitRequest p ell).arcs = network.map pack := rfl
  have hZip (as : List (Arc (Fin n))) :
      (as.map pack).zip (as.map (fun a => f.amount a.tail a.head)) =
        as.map (fun a => (pack a,f.amount a.tail a.head)) := by
    induction as with
    | nil => rfl
    | cons a rest ih => simp [ih]
  refine ⟨f,hCost,P,rfl,?_,extractionPlan_output f rows hMatrix hTop⟩
  intro u
  change (extractionPlan f rows hMatrix hTop).outgoing[u.val] = _
  rw [extractionPlan_outgoing,hArc,hTape,hZip]
  simp only [rows,List.filterMap_map,positiveSplitOutgoing,Function.comp_def,make,pack]
  rfl

end GreedyShortcuts.ChainCoverFlow.SparseInput
