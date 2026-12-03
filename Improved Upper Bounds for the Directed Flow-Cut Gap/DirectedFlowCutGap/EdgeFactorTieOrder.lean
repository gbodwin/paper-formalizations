import DirectedFlowCutGap.EdgeFactorDegreeOrder

/-! Among degree-sorted graphs, discard a labeling if transposing two
vertices of the same outdegree gives a smaller adjacency code. -/
namespace DirectedFlowCutGap.EdgeFactorTieOrder

open BinaryFractionalWalkOracle (Adjacency graph)
open EdgeFactorDegreeOrder (degreeOrdered degreeOrdered_iff degree_relabel graph_injective outDegree relabel relabel_adj)

private def code {n : Nat} (A : Adjacency n) : Nat :=
  BinaryArithmetic.value A.flatten.toList

def check {n : Nat} (A : Adjacency n) : Bool :=
  let degree := Vector.ofFn (outDegree A)
  let value := code A
  (List.finRange n).all fun u => (List.finRange n).all fun v =>
    if u < v ∧ degree[u.val] = degree[v.val] then
      decide (value ≤ code (relabel (Equiv.swap u v) A))
    else true

private theorem check_iff {n : Nat} (A : Adjacency n) :
    check A = true ↔ ∀ u v : Fin n, u < v → outDegree A u = outDegree A v →
      code A ≤ code (relabel (Equiv.swap u v) A) := by
  simp only [check,List.all_eq_true,List.mem_finRange,true_implies,Vector.getElem_ofFn,Fin.eta]
  constructor
  · intro yes u v before equal
    have tied : u < v ∧ outDegree A u = outDegree A v := ⟨before,equal⟩
    simpa only [ite_eq_left tied,decide_eq_true_eq] using yes u v
  · intro yes u v
    split
    · exact decide_eq_true (yes u v ‹_ ∧ _›.1 ‹_ ∧ _›.2)
    · rfl

private theorem relabel_comp {n : Nat} (e f : Equiv.Perm (Fin n)) (A : Adjacency n) :
    relabel f (relabel e A) = relabel (f.trans e) A := by
  apply graph_injective
  ext u v
  simp only [relabel_adj,Equiv.trans_apply]

private theorem ordered_swap {n : Nat} (A : Adjacency n) (u v : Fin n)
    (ordered : degreeOrdered A = true) (equal : outDegree A u = outDegree A v) :
    degreeOrdered (relabel (Equiv.swap u v) A) = true := by
  have preserved (i : Fin n) : outDegree (relabel (Equiv.swap u v) A) i = outDegree A i := by
    rw [degree_relabel]
    by_cases atFirst : i = u
    · subst i
      rw [Equiv.swap_apply_left,equal]
    · by_cases atSecond : i = v
      · subst i
        rw [Equiv.swap_apply_right,equal]
      · rw [Equiv.swap_apply_of_ne_of_ne atFirst atSecond]
  apply (degreeOrdered_iff _).mpr
  intro a b order
  rw [preserved,preserved]
  exact (degreeOrdered_iff _).mp ordered order

/-- A minimum-code degree-ordered relabeling survives the executable swap
check. Relabeling preserves the rounding-factor problem on the same budget. -/
theorem exists_checked_relabel {n : Nat} (A : Adjacency n) : ∃ e : Equiv.Perm (Fin n),
    degreeOrdered (relabel e A) = true ∧ check (relabel e A) = true := by
  classical
  let attained (value : Nat) := ∃ e : Equiv.Perm (Fin n),
    degreeOrdered (relabel e A) = true ∧ code (relabel e A) = value
  have feasible : ∃ value, attained value := by
    obtain ⟨e,ordered⟩ := EdgeFactorDegreeOrder.exists_degree_ordered_relabel A
    exact ⟨_,e,ordered,rfl⟩
  obtain ⟨e,ordered,minimum⟩ := Nat.find_spec feasible
  refine ⟨e,ordered,(check_iff _).mpr ?_⟩
  intro u v _ equal
  rw [minimum,relabel_comp]
  apply Nat.find_min' feasible
  refine ⟨(Equiv.swap u v).trans e,?_,rfl⟩
  rw [← relabel_comp]
  exact ordered_swap _ _ _ ordered equal

end DirectedFlowCutGap.EdgeFactorTieOrder
