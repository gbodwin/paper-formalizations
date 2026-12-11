import DirectedFlowCutGap.MeasuredFallbackCheckedSupport

/-! Keep the ordered positive coordinates in a single stored vector. -/
namespace DirectedFlowCutGap.MeasuredFallbackCoordinates

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalInstanceEdgeFactor (supportDimension supportCoordinates)
open RationalEdgeDecomposition (originalWeight)

private def zeroRead {n : Nat} (flags : Adjacency n) (j : Fin (n*n)) : Bool × Nat :=
  let edge : Edge n := finProdFinEquiv.symm j
  BinaryVectorAccess.readMatrix flags edge.1 edge.2

private def scan {n : Nat} (flags : Adjacency n) : List (Fin (n*n)) → List (Fin (n*n)) × Nat
  | [] => ([],1)
  | j::rest =>
    let cell := zeroRead flags j
    let later := scan flags rest
    (if cell.1 then later.1 else j::later.1,cell.2+later.2+2)

private theorem scan_value {n : Nat} (flags : Adjacency n) (indices : List (Fin (n*n))) :
    (scan flags indices).1 = indices.filter (fun j => !(zeroRead flags j).1) := by
  induction indices with
  | nil => rfl
  | cons j rest ih =>
    cases h : (zeroRead flags j).1 <;> simp [scan,h,ih]

private theorem scan_paid {n width : Nat} (flags : Adjacency n) (indices : List (Fin (n*n))) (dim : n.size ≤ width) :
    (scan flags indices).2 ≤ indices.length*(2*BinaryVectorAccess.budget width+2)+1 := by
  induction indices with
  | nil => simp [scan]
  | cons j rest ih =>
    let edge : Edge n := finProdFinEquiv.symm j
    have seen : (zeroRead flags j).2 ≤ 2*BinaryVectorAccess.budget width :=
      BinaryVectorAccess.readMatrix_paid flags edge.1 edge.2 dim dim
    simp only [scan,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem listed {n : Nat} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) (j : Fin (n*n)) :
    j ∈ (scan flags (List.finRange (n*n))).1 ↔ originalWeight A w (finProdFinEquiv.symm j) ≠ 0 := by
  rcases edge : (finProdFinEquiv.symm j : Edge n) with ⟨s,t⟩
  simp only [scan_value,List.mem_filter,List.mem_finRange,true_and,zeroRead,edge,
    BinaryVectorAccess.readMatrix_value,exactFlags,Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq,ne_eq]

private theorem exactList {n : Nat} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) :
    List.ofFn (supportCoordinates A w) =
      (scan flags (List.finRange (n*n))).1.map finProdFinEquiv.symm := by
  refine RationalInstanceEdgeFactor.supportCoordinates_list A w _ ?_ (listed A w flags exactFlags)
  rw [scan_value]
  exact (List.pairwise_lt_finRange _).filter _

def build {n : Nat} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) :
    Vector (Edge n) (supportDimension A w) × Nat :=
  let kept := scan flags (List.finRange (n*n))
  let ordered := kept.1.map finProdFinEquiv.symm
  have length : ordered.length = supportDimension A w := by
    change ((scan flags (List.finRange (n*n))).1.map finProdFinEquiv.symm).length = _
    rw [← exactList A w flags exactFlags,List.length_ofFn]
  (⟨ordered.toArray,by simpa only [List.size_toArray] using length⟩,kept.2+4*n*n+4)

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (i : Fin (supportDimension A w)) :
    (build A w flags exactFlags).1.get i = supportCoordinates A w i := by
  have ordered := exactList A w flags exactFlags
  apply Option.some.inj
  change some ((build A w flags exactFlags).1[i.val]) = some (supportCoordinates A w i)
  rw [← Vector.getElem?_eq_getElem i.isLt,← Vector.getElem?_toArray]
  change (((scan flags (List.finRange (n*n))).1.map finProdFinEquiv.symm).toArray)[i.val]? = _
  rw [List.getElem?_toArray,← ordered,List.getElem?_ofFn,dite_eq_left i.isLt]

def budget (n width : Nat) : Nat :=
  n*n*(2*BinaryVectorAccess.budget width+2)+1+4*n*n+4

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) (dim : n.size ≤ width) :
    (build A w flags exactFlags).2 ≤ budget n width := by
  have scanned := scan_paid flags (List.finRange (n*n)) dim
  rw [List.length_finRange] at scanned
  exact Nat.add_le_add_right (Nat.add_le_add_right scanned _) _

end DirectedFlowCutGap.MeasuredFallbackCoordinates
