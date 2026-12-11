import DirectedFlowCutGap.ExactEdgeFactorVertexCount
import DirectedFlowCutGap.WeakComponentExactFactor

/-! Evaluate represented weak components in their own vertex spaces. -/
namespace DirectedFlowCutGap.CompactWeakComponentFactor

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open WeakComponentExactFactor (restrictMatrix)
open RationalInstanceEdgeFactor (endpointCap least leastSupported leastSupported_eq least_valid least_le_of_factor)
open scoped NNReal

private def adjacency {m n : ℕ} (A : Adjacency n) (vertices : Fin m → Fin n) : Adjacency m :=
  Vector.ofFn fun s => Vector.ofFn fun t => A[(vertices s).val][(vertices t).val]

private def lengths {m n : ℕ} (w : Weights n) (vertices : Fin m → Fin n) : Weights m :=
  Vector.ofFn fun s => Vector.ofFn fun t => w[(vertices s).val][(vertices t).val]

private theorem adjacency_value {m n : ℕ} (A : Adjacency n) (vertices : Fin m → Fin n)
    (s t : Fin m) : (graph (adjacency A vertices)).Adj s t ↔
      (graph A).Adj (vertices s) (vertices t) := by
  change (adjacency A vertices)[s.val][t.val] = true ↔ A[(vertices s).val][(vertices t).val] = true
  simp [adjacency]

private theorem lengths_value {m n : ℕ} (w : Weights n) (vertices : Fin m → Fin n) (e : Fin m × Fin m) :
    weights (lengths w vertices) e = weights w (vertices e.1,vertices e.2) := by
  simp [lengths,weights,RationalEdgeThresholds.cost,BinaryFractionalWalkOracle.decodeCost]

private theorem isolated_value {n : ℕ} (A : Adjacency n) (label : Fin n → Fin n) (block s t : Fin n) :
    (graph (restrictMatrix A label block)).Adj s t ↔ (graph A).Adj s t ∧ label s = block := by
  change (restrictMatrix A label block)[s.val][t.val] = true ↔ A[s.val][t.val] = true ∧ label s = block
  simp [restrictMatrix]

private def blockList {n : ℕ} (label : Fin n → Fin n) (block : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (label v = block)

private theorem mem_blockList {n : ℕ} (label : Fin n → Fin n) (block v : Fin n) :
    v ∈ blockList label block ↔ label v = block := by
  simp [blockList]

private theorem blockList_injective {n : ℕ} (label : Fin n → Fin n) (block : Fin n) :
    Function.Injective (blockList label block).get := by
  apply List.nodup_iff_injective_get.mp
  exact (List.nodup_finRange n).filter _

private def indexed {n : ℕ} (xs : List (Fin n)) : Fin xs.length → Fin n :=
  let retained := xs.toArray
  fun i => retained[i.val]'(by simpa only [retained,List.size_toArray] using i.isLt)

private theorem indexed_eq {n : ℕ} (xs : List (Fin n)) : indexed xs = xs.get := by
  funext i
  simp only [indexed,List.getElem_toArray,List.get_eq_getElem]

private theorem compact_factor_iff {n : ℕ} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin n) (same : ∀ s t, (graph A).Adj s t → label s = label t)
    (block : Fin n) (nonempty : 0 < (blockList label block).length) (α : ℝ) :
    HasEdgeRoundingFactor (graph (restrictMatrix A label block)) (weights w) α ↔
      HasEdgeRoundingFactor (graph (adjacency A (blockList label block).get))
        (weights (lengths w (blockList label block).get)) α := by
  let xs := blockList label block
  let _ : Nonempty (Fin xs.length) := ⟨⟨0,nonempty⟩⟩
  let place : Fin xs.length ↪ Fin n := ⟨xs.get,blockList_injective label block⟩
  have onBlock (i : Fin xs.length) : label (xs.get i) = block :=
    (mem_blockList label block _).mp (List.mem_iff_get.mpr ⟨i,rfl⟩)
  have covers (s t : Fin n) : (graph (restrictMatrix A label block)).Adj s t ↔
      ∃ i j, place i = s ∧ place j = t ∧ (graph (adjacency A xs.get)).Adj i j := by
    rw [isolated_value]
    constructor
    · rintro ⟨edge,hs⟩
      have ht := (same s t edge).symm.trans hs
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem_blockList label block s).mpr hs)
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((mem_blockList label block t).mpr ht)
      change xs.get i = s at hi
      change xs.get j = t at hj
      exact ⟨i,j,hi,hj,(adjacency_value A xs.get i j).mpr (by simpa only [hi,hj] using edge)⟩
    · rintro ⟨i,j,rfl,rfl,edge⟩
      exact ⟨(adjacency_value A xs.get i j).mp edge,onBlock i⟩
  have sameWeights : weights (lengths w xs.get) = fun e => weights w (place e.1,place e.2) := by
    funext e
    exact lengths_value w xs.get e
  change _ ↔ HasEdgeRoundingFactor (graph (adjacency A xs.get)) (weights (lengths w xs.get)) α
  rw [sameWeights]
  exact ExactFlowCutGap.edge_factor_embedding_iff place _ _ covers (weights w) α

private theorem least_compact_eq {n : ℕ} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin n) (same : ∀ s t, (graph A).Adj s t → label s = label t)
    (block : Fin n) (member : block ∈ Finset.univ.image label) :
    least (adjacency A (blockList label block).get) (lengths w (blockList label block).get) =
      least (restrictMatrix A label block) w := by
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp member
  obtain ⟨i,_⟩ := List.mem_iff_get.mp ((mem_blockList label block v).mpr hv)
  have positive : 0 < (blockList label block).length := Nat.zero_lt_of_lt i.isLt
  apply le_antisymm
  · exact least_le_of_factor _ _ _ ((compact_factor_iff A w label same block positive _).mp (least_valid _ _))
  · exact least_le_of_factor _ _ _ ((compact_factor_iff A w label same block positive _).mpr (least_valid _ _))


/-- Apply an exact local evaluator to each represented weak component in
its own vertex space. The ambient input determines the labels once. -/
def evaluateUsing (choose : ∀ {m : ℕ}, Adjacency m → Weights m → ℕ)
    {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  let retained := (AutomaticWeakLabels.derive A).1
  let label := fun u : Fin n => retained[u.val]
  (Finset.univ.image label).sup fun block =>
    let xs := blockList label block
    let vertex := indexed xs
    choose (adjacency A vertex) (lengths w vertex)

theorem evaluateUsing_factor (choose : ∀ {m : ℕ}, Adjacency m → Weights m → ℕ)
    (exact : ∀ {m : ℕ} (A : Adjacency m) (w : Weights m), choose A w = least A w)
    {n : ℕ} (A : Adjacency n) (w : Weights n) :
    evaluateUsing choose A w = least A w := by
  rw [← leastSupported_eq,← WeakComponentExactFactor.leastByComponent_eq]
  let label (u : Fin n) := (AutomaticWeakLabels.derive A).1[u.val]
  have same (s t : Fin n) (edge : (graph A).Adj s t) : label s = label t :=
    AutomaticWeakLabels.adjacent A edge
  change (Finset.univ.image label).sup (fun b =>
      choose (adjacency A (indexed (blockList label b))) (lengths w (indexed (blockList label b)))) =
    (Finset.univ.image label).sup (fun b => leastSupported (restrictMatrix A label b) w)
  refine Finset.sup_congr rfl fun b hb => ?_
  rw [indexed_eq,exact,leastSupported_eq]
  exact least_compact_eq A w label same b hb

def evaluate {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ := evaluateUsing leastSupported A w

theorem evaluate_factor {n : ℕ} (A : Adjacency n) (w : Weights n) :
    evaluate A w = least A w :=
  evaluateUsing_factor leastSupported leastSupported_eq A w

end DirectedFlowCutGap.CompactWeakComponentFactor
