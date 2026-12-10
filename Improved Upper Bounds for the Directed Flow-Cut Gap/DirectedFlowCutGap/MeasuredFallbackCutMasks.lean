import DirectedFlowCutGap.StoredCorridorCutMask
import DirectedFlowCutGap.StoredCorridorClosure

/-! Materialize candidate subsets in the exact sublist order with stored
Boolean masks. The counter includes the paid mask writes at each level. -/
namespace DirectedFlowCutGap.MeasuredFallbackCutMasks

open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask empty toCut addEdge addEdgeBudget)
open EncodedRoundingInput (arrayBound tabulate tabulate_get tabulate_bound)
open EncodedArrayStorage (readCallback)
open BinaryFractionalWalkOracle (Adjacency)
open MeasuredDirectDemandMask (labelEq labelEq_value labelEq_paid table table_cell tableBudget table_paid)

def enumerate {n : Nat} : List (Edge n) → List (Mask n) × Nat
  | [] => ([empty n],arrayBound (n*n)+1)
  | edge::rest =>
    let excluded := enumerate rest
    let included := excluded.1.map (fun mask => addEdge mask edge)
    (excluded.1 ++ included.map Prod.fst,excluded.2+(included.map Prod.snd).sum+2*excluded.1.length)

theorem enumerate_length {n : Nat} (edges : List (Edge n)) :
    (enumerate edges).1.length = 2^edges.length := by
  induction edges with
  | nil => rfl
  | cons a tail ih =>
    simp only [enumerate,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]
    omega

theorem enumerate_cuts {n : Nat} (edges : List (Edge n)) :
    (enumerate edges).1.map toCut = edges.reverse.sublists.map List.toFinset := by
  induction edges with
  | nil => simp [enumerate,StoredCorridorCutMask.empty_cut]
  | cons edge rest ih =>
    have withEdge (mask : Mask n) := StoredCorridorCutMask.addEdge_cut mask edge
    have appendEdge (subset : List (Edge n)) : (subset ++ [edge]).toFinset = insert edge subset.toFinset := by
      ext e
      simp
    simp only [enumerate,List.map_append,List.reverse_cons,List.sublists_concat]
    rw [show (List.map Prod.fst ((enumerate rest).1.map (fun mask => addEdge mask edge))).map toCut =
        ((enumerate rest).1.map toCut).map (insert edge) by
      simp only [List.map_map,Function.comp_def,withEdge],ih]
    simp only [List.map_map,Function.comp_def,appendEdge]

def budget (n count : Nat) : Nat := 2^count*(arrayBound (n*n)+addEdgeBudget n+2)

theorem enumerate_paid {n : Nat} (edges : List (Edge n)) :
    (enumerate edges).2 ≤ budget n edges.length := by
  induction edges with
  | nil => unfold enumerate budget; simp; omega
  | cons edge rest ih =>
    let excluded := enumerate rest
    let fees := (excluded.1.map (fun mask => addEdge mask edge)).map Prod.snd
    have count : excluded.1.length = 2^rest.length := enumerate_length rest
    have feeCount : fees.length=excluded.1.length := by simp [fees]
    have each : ∀ x ∈ fees, x ≤ addEdgeBudget n := by
      intro x seen
      obtain ⟨issued,listed,rfl⟩ := List.mem_map.mp seen
      obtain ⟨mask,_,rfl⟩ := List.mem_map.mp listed
      exact StoredCorridorCutMask.addEdge_paid mask edge
    have includeFee := List.sum_le_length_nsmul _ _ each
    rw [feeCount,nsmul_eq_mul] at includeFee
    let cap := arrayBound (n*n)+addEdgeBudget n+2
    have already : excluded.2 ≤ 2^rest.length*cap := ih
    have next : fees.sum+2*excluded.1.length ≤ 2^rest.length*cap := by
      calc
        _ ≤ excluded.1.length*addEdgeBudget n+2*excluded.1.length := Nat.add_le_add_right includeFee _
        _ = 2^rest.length*(addEdgeBudget n+2) := by rw [count]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by unfold cap; omega)
    change excluded.2+fees.sum+2*excluded.1.length ≤ 2^(rest.length+1)*cap
    rw [Nat.add_assoc]
    exact (Nat.add_le_add already next).trans_eq (by rw [Nat.pow_succ]; ring)

private def eraseCell {n : Nat} (mask : Mask n) (edge : Edge n) (i : Fin (n*n)) : Bool × Nat :=
  let other := finProdFinEquiv.symm i
  let row := labelEq edge.1 other.1
  let column := labelEq edge.2 other.2
  if row.1 && column.1 then (false,row.2+column.2+2)
  else
    let old := readCallback mask i
    (old.1,row.2+column.2+old.2+2)

def erase {n : Nat} (mask : Mask n) (edge : Edge n) : Mask n × Nat := tabulate (eraseCell mask edge)

theorem erase_cut {n : Nat} (mask : Mask n) (edge : Edge n) :
    toCut (erase mask edge).1 = (toCut mask).erase edge := by
  ext other
  simp only [StoredCorridorCutMask.mem_toCut,Finset.mem_erase,erase,StoredCorridorCutMask.read,readCallback,tabulate_get,
    eraseCell,Equiv.symm_apply_apply,labelEq_value]
  by_cases same : edge=other
  · simp [same]
  · have different : ¬ (edge.1=other.1 ∧ edge.2=other.2) := fun equal => same (Prod.ext equal.1 equal.2)
    simp [different,Ne.symm same]

theorem erase_paid {n : Nat} (mask : Mask n) (edge : Edge n) : (erase mask edge).2 ≤ addEdgeBudget n := by
  apply tabulate_bound
  intro i
  have row := labelEq_paid edge.1 (finProdFinEquiv.symm i).1
  have column := labelEq_paid edge.2 (finProdFinEquiv.symm i).2
  simp only [eraseCell,readCallback]
  split <;> dsimp only <;> omega

private def flags {n : Nat} (mask : Mask n) := table (fun s t => StoredCorridorCutMask.read mask (s,t))

private theorem flags_value {n : Nat} (mask : Mask n) : (flags mask).1 = DirectDemandWire.mask (toCut mask) := by
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro t ht
  rw [flags,table_cell _ ⟨s,hs⟩ ⟨t,ht⟩]
  simp only [DirectDemandWire.mask,Vector.getElem_ofFn,StoredCorridorCutMask.mem_toCut]
  cases StoredCorridorCutMask.read mask (⟨s,hs⟩,⟨t,ht⟩) with
  | mk bit paid => cases bit <;> rfl

def check {n : Nat} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) : Bool × Nat :=
  if D.isEmpty then (true,1)
  else
    let packed := flags mask
    let result := MeasuredDirectDemandClosure.packedChecks A D packed.1
    (result.1,packed.2+result.2+2)

theorem check_value {n : Nat} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) :
    (check A D mask).1 = (StoredCorridorClosure.check A D (toCut mask)).1 := by
  rw [StoredCorridorClosure.check_value]
  apply Bool.eq_iff_iff.mpr
  rw [RationalExactEdgeOracle.corridorFeasible_iff]
  cases D with
  | nil => simp [check,IsIntegralEdgeCut]
  | cons first rest =>
    simp only [check,List.isEmpty_cons,Bool.false_eq_true,ite_false,flags_value,
      MeasuredDirectDemandClosure.packedChecks_value,MeasuredDirectDemandClosure.checks_value]

def checkBudget (n demandCount : Nat) : Nat :=
  tableBudget n 7+MeasuredDirectDemandClosure.packedChecksBudget n demandCount+2

theorem check_paid {n : Nat} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) :
    (check A D mask).2 ≤ checkBudget n D.length := by
  unfold check
  split
  · unfold checkBudget; omega
  · have packed : (flags mask).2 ≤ tableBudget n 7 := table_paid _ (fun _ _ => le_rfl)
    exact Nat.add_le_add_right (Nat.add_le_add packed (MeasuredDirectDemandClosure.packedChecks_paid A D (flags mask).1)) 2

end DirectedFlowCutGap.MeasuredFallbackCutMasks
