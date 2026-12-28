import SuffixReview
import RestorableShortestPaths.Suffix38
namespace SuffixReview
open RestorableShortestPaths RestorableShortestPaths.AppendixTree
variable {ds : List Nat} {d : Nat}

theorem same_ranges (j : Fin d) (q : Leaf ds) (x : Leaf (d::ds)) :
    x ∈ suffix j q ↔ x ∈ Suffix38.suffix (.branch j q) := by
  cases x with
  | branch k p =>
    rw [in_suffix,Suffix38.corrected_indices]
    omega

theorem same_failures (j : Fin d) (q : Leaf ds) (e : Arc Node) :
    e ∈ failed j q ↔ e ∈ (Suffix38.suffix (.branch j q)).flatMap Leaf.faults := by
  simp only [failed,List.mem_flatMap,same_ranges]

theorem same_union (j : Fin d) (q : Leaf ds) :
    ((failed j q).map undirected).toFinset =
      (((Suffix38.suffix (.branch j q)).flatMap Leaf.faults).map undirected).toFinset := by
  ext z
  simp only [List.mem_toFinset,List.mem_map,same_failures]

theorem same_finite_union (j : Fin d) (q : Leaf ds) :
    let z := Leaf.branch j q
    let f := fun e => undirected (Comb.promote z e)
    ((failed j q).map f).toFinset =
      (((Suffix38.suffix z).flatMap Leaf.faults).map f).toFinset := by
  dsimp only
  ext z
  simp only [List.mem_toFinset,List.mem_map,same_failures]

#print axioms same_ranges
#print axioms same_failures
#print axioms same_union
#print axioms same_finite_union
end SuffixReview
