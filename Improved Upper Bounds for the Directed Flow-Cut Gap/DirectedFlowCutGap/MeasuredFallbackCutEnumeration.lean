import DirectedFlowCutGap.StoredCorridorClosure
import DirectedFlowCutGap.RationalInstanceEdgeFactor
import DirectedFlowCutGap.ChargedEdgeThresholdDemands
import DirectedFlowCutGap.MeasuredFallbackCutMasks

/-! Use measured Boolean closure for each reached feasibility or
single-restoration check in the exact instance-factor cut inventory. -/
namespace DirectedFlowCutGap.MeasuredFallbackCutEnumeration

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge candidates)
open RationalEdgeDecomposition (originalWeight)
open BinaryRational (StoredBounded)

private def filterWithWork {α : Type} (check : α → Bool × Nat) : List α → List α × Nat
  | [] => ([],0)
  | a::tail =>
    let first := check a
    let rest := filterWithWork check tail
    (if first.1 then a::rest.1 else rest.1,first.2+rest.2+1)

private def filterForward {α : Type} (check : α → Bool × Nat) : List α → Nat → List α → List α × Nat
  | kept,spent,[] => (kept.reverse,spent)
  | kept,spent,a::tail =>
    let first := check a
    filterForward check (if first.1 then a::kept else kept) (spent+first.2+1) tail

private theorem filterForward_value {α : Type} (check : α → Bool × Nat) (xs kept : List α) (spent : Nat) :
    filterForward check kept spent xs = (kept.reverse ++ (filterWithWork check xs).1,spent+(filterWithWork check xs).2) := by
  induction xs generalizing kept spent with
  | nil => simp [filterForward,filterWithWork]
  | cons a tail ih =>
    cases selected : (check a).1 <;>
      simp [filterForward,filterWithWork,selected,ih,List.append_assoc,Nat.add_assoc] <;> omega

private def filterTail {α : Type} (check : α → Bool × Nat) (xs : List α) : List α × Nat :=
  filterForward check [] 0 xs

@[csimp] private theorem filterWithWork_compiler_eq : @filterWithWork = @filterTail := by
  funext α check xs
  simp [filterTail,filterForward_value]

private theorem filterWithWork_value {α : Type} (check : α → Bool × Nat) (xs : List α) :
    (filterWithWork check xs).1 = xs.filter (fun x => (check x).1) := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp only [filterWithWork,List.filter_cons,ih]

private theorem filterWithWork_paid {α : Type} (check : α → Bool × Nat) (xs : List α) (cap : Nat)
    (paid : ∀ x ∈ xs, (check x).2 ≤ cap) : (filterWithWork check xs).2 ≤ xs.length*(cap+1) := by
  induction xs with
  | nil => simp [filterWithWork]
  | cons x tail ih =>
    have first := paid x List.mem_cons_self
    have rest := ih (fun y seen => paid y (List.mem_cons_of_mem x seen))
    simp only [filterWithWork,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def allWithWork {α : Type} (check : α → Bool × Nat) : List α → Bool × Nat
  | [] => (true,0)
  | a::tail =>
    let first := check a
    if first.1 then let rest := allWithWork check tail; (rest.1,first.2+rest.2+1)
    else (false,first.2+1)

private def allForward {α : Type} (check : α → Bool × Nat) : Nat → List α → Bool × Nat
  | spent,[] => (true,spent)
  | spent,a::tail =>
    let first := check a
    let paid := spent+first.2+1
    if first.1 then allForward check paid tail else (false,paid)

private theorem allForward_value {α : Type} (check : α → Bool × Nat) (xs : List α) (spent : Nat) :
    allForward check spent xs = ((allWithWork check xs).1,spent+(allWithWork check xs).2) := by
  induction xs generalizing spent with
  | nil => simp [allForward,allWithWork]
  | cons a tail ih =>
    cases accepted : (check a).1
    · simp [allForward,allWithWork,accepted,Nat.add_assoc]
    · simp [allForward,allWithWork,accepted,ih,Nat.add_assoc]
      omega

private def allTail {α : Type} (check : α → Bool × Nat) (xs : List α) : Bool × Nat := allForward check 0 xs

@[csimp] private theorem allWithWork_compiler_eq : @allWithWork = @allTail := by
  funext α check xs
  simp [allTail,allForward_value]

private theorem allWithWork_value {α : Type} (check : α → Bool × Nat) (xs : List α) :
    (allWithWork check xs).1 = xs.all (fun x => (check x).1) := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases found : (check a).1 <;> simp [allWithWork,found,ih]

private theorem allWithWork_paid {α : Type} (check : α → Bool × Nat) (xs : List α) (cap : Nat)
    (paid : ∀ x ∈ xs, (check x).2 ≤ cap) : (allWithWork check xs).2 ≤ xs.length*(cap+1) := by
  induction xs with
  | nil => simp [allWithWork]
  | cons x tail ih =>
    have first := paid x List.mem_cons_self
    have rest := ih (fun y seen => paid y (List.mem_cons_of_mem x seen))
    simp only [allWithWork,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> dsimp only <;> omega

private def allowedArcs {n : Nat} (A : Adjacency n) (avoid : Finset (Edge n)) : List (Edge n) :=
  let arcs := (RetainedTapeInput.allPairs n).filter fun e => A[e.1.val][e.2.val]
  arcs.filter fun e => e ∉ avoid

private def masks {n : Nat} (A : Adjacency n) (avoid : Finset (Edge n)) : List (Finset (Edge n)) :=
  (allowedArcs A avoid).sublists.map List.toFinset

private theorem allowed_length {n : Nat} (A : Adjacency n) (avoid : Finset (Edge n)) :
    (allowedArcs A avoid).length ≤ n*n := by
  have count : (RetainedTapeInput.allPairs n).length=n*n := by simp [RetainedTapeInput.allPairs]
  exact (List.length_filter_le ..).trans ((List.length_filter_le ..).trans_eq count)

private theorem masks_length {n : Nat} (A : Adjacency n) (avoid : Finset (Edge n)) :
    (masks A avoid).length ≤ 2^(n*n) := by
  simp only [masks,List.length_map,List.length_sublists]
  exact Nat.pow_le_pow_right (by decide) (allowed_length A avoid)

private theorem masks_edges {n : Nat} (A : Adjacency n) (avoid X : Finset (Edge n)) (seen : X ∈ masks A avoid) :
    X ⊆ graphEdges (graph A) := by
  intro e present
  obtain ⟨sub,fromAllowed,rfl⟩ := List.mem_map.mp seen
  have allowed := (List.mem_sublists.mp fromAllowed).subset (List.mem_toFinset.mp present)
  exact (mem_graphEdges (graph A) e).mpr ((List.mem_filter.mp (List.mem_filter.mp allowed).1).2)

private theorem accepted_eq {n : Nat} (A : Adjacency n) (w : Weights n) (avoid X : Finset (Edge n))
    (seen : X ∈ masks A avoid) : (StoredCorridorClosure.check A (demands A w) X).1 =
      RationalExactEdgeOracle.checkDemandCut A (demands A w) X := by
  apply Bool.eq_iff_iff.mpr
  rw [StoredCorridorClosure.check_value,RationalExactEdgeOracle.corridorFeasible_iff,
    RationalExactEdgeOracle.checkDemandCut_original_iff]
  exact ⟨fun cut => ⟨masks_edges A avoid X seen,cut⟩,And.right⟩

private def zeroArcs {n : Nat} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  Finset.univ.filter fun e => originalWeight A w e=0

private def restorations {n : Nat} (X : Finset (Edge n)) : List (Edge n) :=
  (RetainedTapeInput.allPairs n).filter fun e => e ∈ X

private def restorationCell {n : Nat} (A : Adjacency n) (D : List (Edge n)) (mask : StoredCorridorCutMask.Mask n)
    (e : Edge n) : Bool × Nat :=
  let bit := StoredCorridorCutMask.read mask e
  if bit.1 then
    let erased := MeasuredFallbackCutMasks.erase mask e
    let accepted := MeasuredFallbackCutMasks.check A D erased.1
    (!accepted.1,bit.2+erased.2+accepted.2)
  else (true,bit.2)

private def restorationCheck {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (mask : StoredCorridorCutMask.Mask n) : Bool × Nat :=
  allWithWork (restorationCell A D mask) (RetainedTapeInput.allPairs n)

private theorem restorationCheck_value {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (mask : StoredCorridorCutMask.Mask n) : (restorationCheck A D mask).1 =
      (restorations (StoredCorridorCutMask.toCut mask)).all (fun e =>
        !(RationalExactEdgeOracle.corridorFeasible A D ((StoredCorridorCutMask.toCut mask).erase e))) := by
  rw [restorationCheck,allWithWork_value,restorations,List.all_filter]
  congr 1
  funext e
  have read := StoredCorridorCutMask.mem_toCut mask e
  cases found : (StoredCorridorCutMask.read mask e).1 with
  | false =>
    have absent : e ∉ StoredCorridorCutMask.toCut mask := by simp only [read,found,Bool.false_eq_true,not_false_eq_true]
    simp [restorationCell,found,absent]
  | true =>
    have present := read.mpr found
    simp only [restorationCell,found,ite_true,present,decide_true,Bool.not_true,Bool.false_or,
      MeasuredFallbackCutMasks.check_value,MeasuredFallbackCutMasks.erase_cut,StoredCorridorClosure.check_value]

def buildPreparedMasks {n : Nat} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    List (StoredCorridorCutMask.Mask n) × Nat :=
  let enumeration := MeasuredFallbackCutMasks.enumerate (allowedArcs A avoid).reverse
  let reachable := filterWithWork (MeasuredFallbackCutMasks.check A D) enumeration.1
  let minimal := filterWithWork (restorationCheck A D) reachable.1
  (minimal.1,enumeration.2+reachable.2+minimal.2)

def buildPrepared {n : Nat} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    List (Finset (Edge n)) × Nat :=
  let computed := buildPreparedMasks A D avoid
  (computed.1.map StoredCorridorCutMask.toCut,computed.2)

theorem buildPrepared_value {n : Nat} (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n))
    (support : avoid = Finset.univ.filter (fun e => originalWeight A w e=0)) :
    (buildPrepared A (demands A w) avoid).1 = RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w := by
  rw [show avoid = zeroArcs A w from support]
  have checked : (filterWithWork (StoredCorridorClosure.check A (demands A w)) (masks A (zeroArcs A w))).1 =
      candidates A (demands A w) (zeroArcs A w) := by
    rw [filterWithWork_value]
    rw [RationalExactEdgeOracle.candidates,RationalExactEdgeOracle.checkCut_compiler_eq]
    change _ = (masks A (zeroArcs A w)).filter (RationalExactEdgeOracle.checkDemandCut A (demands A w))
    exact List.filter_congr (fun X seen => accepted_eq A w _ X seen)
  have ordered : (MeasuredFallbackCutMasks.enumerate (allowedArcs A (zeroArcs A w)).reverse).1.map
      StoredCorridorCutMask.toCut = masks A (zeroArcs A w) := by
    simp only [MeasuredFallbackCutMasks.enumerate_cuts,List.reverse_reverse,masks]
  let ds := demands A w
  let raw := (MeasuredFallbackCutMasks.enumerate (allowedArcs A (zeroArcs A w)).reverse).1
  let first := (filterWithWork (MeasuredFallbackCutMasks.check A ds) raw).1
  have candidates_exact : first.map StoredCorridorCutMask.toCut = candidates A ds (zeroArcs A w) := by
    simp only [first,filterWithWork_value,MeasuredFallbackCutMasks.check_value]
    calc
      _ = (raw.map StoredCorridorCutMask.toCut).filter (fun cut => (StoredCorridorClosure.check A ds cut).1) :=
        (List.filter_map (l := raw) (f := StoredCorridorCutMask.toCut)
          (p := fun cut => (StoredCorridorClosure.check A ds cut).1)).symm
      _ = _ := by simpa only [raw,ordered,← filterWithWork_value] using checked
  change ((filterWithWork (restorationCheck A ds) first).1.map StoredCorridorCutMask.toCut) = _
  simp only [filterWithWork_value,restorationCheck_value]
  let minimal := fun cut => (restorations cut).all (fun e => !(RationalExactEdgeOracle.corridorFeasible A ds (cut.erase e)))
  calc
    _ = (first.map StoredCorridorCutMask.toCut).filter minimal :=
      (List.filter_map (l := first) (f := StoredCorridorCutMask.toCut) (p := minimal)).symm
    _ = _ := by rw [candidates_exact]; rfl

theorem buildPreparedMasks_value {n : Nat} (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n))
    (support : avoid = Finset.univ.filter (fun e => originalWeight A w e=0)) :
    (buildPreparedMasks A (demands A w) avoid).1.map StoredCorridorCutMask.toCut =
      RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w :=
  buildPrepared_value A w avoid support

def preparedBudget (n demandCount : Nat) : Nat :=
  let each := MeasuredFallbackCutMasks.checkBudget n demandCount
  let restoration := 7+StoredCorridorCutMask.addEdgeBudget n+each
  MeasuredFallbackCutMasks.budget n (n*n)+2^(n*n)*(each+1)+2^(n*n)*(n*n*(restoration+1)+1)

theorem buildPrepared_paid {n : Nat} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    (buildPrepared A D avoid).2 ≤ preparedBudget n D.length := by
  let enumerated := MeasuredFallbackCutMasks.enumerate (allowedArcs A avoid).reverse
  let raw := enumerated.1
  let feasible := filterWithWork (MeasuredFallbackCutMasks.check A D) raw
  let cost := MeasuredFallbackCutMasks.checkBudget n D.length
  let restoration := 7+StoredCorridorCutMask.addEdgeBudget n+cost
  have count : raw.length ≤ 2^(n*n) := by
    dsimp only [raw,enumerated]
    rw [MeasuredFallbackCutMasks.enumerate_length,List.length_reverse]
    exact Nat.pow_le_pow_right (by decide) (allowed_length A avoid)
  have initial : feasible.2 ≤ raw.length*(cost+1) :=
    filterWithWork_paid _ _ _ (fun mask _ => MeasuredFallbackCutMasks.check_paid A D mask)
  have kept : feasible.1.length ≤ 2^(n*n) := by
    dsimp [feasible]
    rw [filterWithWork_value]
    exact (List.length_filter_le ..).trans count
  have single (mask) : (restorationCheck A D mask).2 ≤ n*n*(restoration+1) := by
    have length : (RetainedTapeInput.allPairs n).length=n*n := by simp [RetainedTapeInput.allPairs]
    have perEdge (e) : (restorationCell A D mask e).2 ≤ restoration := by
      unfold restorationCell
      dsimp only
      split
      · exact Nat.add_le_add (Nat.add_le_add (show (StoredCorridorCutMask.read mask e).2 ≤ 7 from le_rfl)
          (MeasuredFallbackCutMasks.erase_paid mask e)) (MeasuredFallbackCutMasks.check_paid A D _)
      · dsimp [StoredCorridorCutMask.read,EncodedArrayStorage.readCallback,restoration]
        omega
    have evaluated := allWithWork_paid (restorationCell A D mask) (RetainedTapeInput.allPairs n) restoration
      (fun e _ => perEdge e)
    rw [length] at evaluated
    exact evaluated
  have done := filterWithWork_paid (restorationCheck A D) feasible.1 _ (fun mask _ => single mask)
  have issued : (MeasuredFallbackCutMasks.enumerate (allowedArcs A avoid).reverse).2 ≤
      MeasuredFallbackCutMasks.budget n (n*n) := by
    refine (MeasuredFallbackCutMasks.enumerate_paid _).trans ?_
    rw [List.length_reverse]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (allowed_length A avoid))
  change enumerated.2+feasible.2+(filterWithWork (restorationCheck A D) feasible.1).2 ≤ _
  exact Nat.add_le_add (Nat.add_le_add issued (initial.trans (Nat.mul_le_mul_right _ count)))
    (done.trans (Nat.mul_le_mul_right _ kept))

private def restoreWithSet {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) : Bool × Nat :=
  allWithWork (fun e => let accepted := StoredCorridorClosure.check A D (X.erase e); (!accepted.1,accepted.2))
    (restorations X)

def build {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  let ds := ChargedEdgeThresholdDemands.demands A w
  let reachable := filterWithWork (StoredCorridorClosure.check A ds.1) (masks A (zeroArcs A w))
  let minimal := filterWithWork (restoreWithSet A ds.1) reachable.1
  (minimal.1,ds.2+reachable.2+minimal.2)

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (build A w).1 = RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w := by
  have checked : (filterWithWork (StoredCorridorClosure.check A (demands A w)) (masks A (zeroArcs A w))).1 =
      candidates A (demands A w) (zeroArcs A w) := by
    rw [filterWithWork_value]
    rw [RationalExactEdgeOracle.candidates,RationalExactEdgeOracle.checkCut_compiler_eq]
    change _ = (masks A (zeroArcs A w)).filter (RationalExactEdgeOracle.checkDemandCut A (demands A w))
    exact List.filter_congr (fun X seen => accepted_eq A w _ X seen)
  simp only [build,ChargedEdgeThresholdDemands.demands_value,checked,filterWithWork_value,restoreWithSet,allWithWork_value,
    StoredCorridorClosure.check_value]
  rfl

def budget (n width demandCount : Nat) : Nat :=
  let each := StoredCorridorClosure.checkBudget n demandCount+1
  ChargedEdgeThresholdDemands.demandBudget n width+2^(n*n)*each+2^(n*n)*(n*n*each+1)

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (build A w).2 ≤ budget n width (demands A w).length := by
  let D := (ChargedEdgeThresholdDemands.demands A w).1
  let raw := masks A (zeroArcs A w)
  let feasible := filterWithWork (StoredCorridorClosure.check A D) raw
  let cost := StoredCorridorClosure.checkBudget n D.length
  have listed := ChargedEdgeThresholdDemands.demands_paid A w fit
  have initial : feasible.2 ≤ raw.length*(cost+1) :=
    filterWithWork_paid _ _ _ (fun X _ => StoredCorridorClosure.check_paid A D X)
  have kept : feasible.1.length ≤ 2^(n*n) := by
    dsimp [feasible]
    rw [filterWithWork_value]
    exact (List.length_filter_le ..).trans (masks_length A _)
  have single (X) : (restoreWithSet A D X).2 ≤ n*n*(cost+1) := by
    have count : (restorations X).length ≤ n*n := by
      have length : (RetainedTapeInput.allPairs n).length=n*n := by simp [RetainedTapeInput.allPairs]
      exact (List.length_filter_le ..).trans_eq length
    exact (allWithWork_paid (fun e => let accepted := StoredCorridorClosure.check A D (X.erase e); (!accepted.1,accepted.2))
      _ _ (fun e _ => StoredCorridorClosure.check_paid A D (X.erase e))).trans
      (Nat.mul_le_mul_right _ count)
  have done := filterWithWork_paid (restoreWithSet A D) feasible.1 _ (fun X _ => single X)
  have size : D.length = (demands A w).length := congrArg List.length (ChargedEdgeThresholdDemands.demands_value A w)
  have total := Nat.add_le_add (Nat.add_le_add listed (initial.trans (Nat.mul_le_mul_right _ (masks_length A _))))
    (done.trans (Nat.mul_le_mul_right _ kept))
  change (build A w).2 ≤ ChargedEdgeThresholdDemands.demandBudget n width+
    2^(n*n)*(StoredCorridorClosure.checkBudget n (demands A w).length+1)+
    2^(n*n)*(n*n*(StoredCorridorClosure.checkBudget n (demands A w).length+1)+1)
  rwa [← size]

end DirectedFlowCutGap.MeasuredFallbackCutEnumeration
