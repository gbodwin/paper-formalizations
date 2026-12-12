import DirectedFlowCutGap.MachineRowMajorMaskRead
import DirectedFlowCutGap.StoredCorridorCutMask
import DirectedFlowCutGap.BinaryCertificateGuard
import DirectedFlowCutGap.RationalClippedThresholdDistance
import DirectedFlowCutGap.MeasuredDirectDemandClosure

/-! Record demand preparation, incidence reads, residual reachability and scalar
arithmetic for the original-graph upper certificate check. -/
namespace DirectedFlowCutGap.MeasuredUpperCertificateGuard

open BinaryCertificateGuard (massValue normalize marginal)
open BinaryFractionalWalkOracle (Adjacency graph adjacent)
open BinaryRational (Fraction StoredBounded)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (Good)
open RationalExactEdgeOracle (Edge)
open RationalClippedThresholdDistance (rows prepareRows demandsPrepared)
open MeasuredDirectDemandClosure (packedChecks packedChecksBudget)

private def incidenceCell {n : Nat} (A mask : Adjacency n) (e : Edge n) : Bool × Nat :=
  let selected := adjacent mask e.1 e.2
  let actual := adjacent A e.1 e.2
  (!selected.1 || actual.1,selected.2+actual.2+4)

private def incidence {n : Nat} (A mask : Adjacency n) : Bool × Nat :=
  let scanned := (RetainedTapeInput.allPairs n).map (incidenceCell A mask)
  (scanned.all Prod.fst,(scanned.map Prod.snd).sum)

private theorem incidence_value {n : Nat} (A : Adjacency n) (X : Finset (Edge n)) :
    (incidence A (DirectDemandWire.mask X)).1 = true ↔ X ⊆ graphEdges (graph A) := by
  simp only [incidence,List.all_eq_true,List.mem_map]
  constructor
  · intro good e selected
    have cell := good (incidenceCell A (DirectDemandWire.mask X) e)
      ⟨e,RetainedTapeInput.mem_allPairs e,rfl⟩
    apply (mem_graphEdges _ _).mpr
    change A[e.1.val][e.2.val] = true
    simpa [incidenceCell,adjacent,DirectDemandWire.mask,EncodedArrayStorage.readCallback,selected] using cell
  · rintro good _ ⟨⟨s,t⟩,_,rfl⟩
    by_cases selected : (s,t) ∈ X
    · have actual := (mem_graphEdges _ _).mp (good selected)
      change A[s.val][t.val] = true at actual
      simp [incidenceCell,adjacent,DirectDemandWire.mask,EncodedArrayStorage.readCallback,selected,actual]
    · simp [incidenceCell,adjacent,DirectDemandWire.mask,EncodedArrayStorage.readCallback,selected]

private theorem incidence_paid {n : Nat} (A mask : Adjacency n) :
    (incidence A mask).2 ≤ n*n*40 := by
  let scanned := (RetainedTapeInput.allPairs n).map (incidenceCell A mask)
  have fee (r : Bool × Nat) (member : r ∈ scanned) : r.2 ≤ 40 := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    exact le_rfl
  have count : scanned.length = n*n := by simp [scanned,RetainedTapeInput.allPairs]
  have total := RawWeightedMasses.total_le_length_mul scanned 40 fee
  change (scanned.map Prod.snd).sum ≤ scanned.length*40 at total
  exact count ▸ total

private def cutCheck {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) :
    Bool × Nat :=
  let mask := DirectDemandWire.mask X
  let edges := incidence A mask
  let closure := packedChecks A D mask
  (edges.1 && closure.1,edges.2+closure.2+4)

private theorem cutCheck_value {n : Nat} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n)) :
    (cutCheck A (demands A w) X).1 = RationalExactEdgeOracle.checkDemandCut A (demands A w) X := by
  apply Bool.eq_iff_iff.mpr
  rw [RationalExactEdgeOracle.checkDemandCut_original_iff]
  simp only [cutCheck,Bool.and_eq_true,incidence_value,MeasuredDirectDemandClosure.packedChecks_value,
    MeasuredDirectDemandClosure.checks_value,Good]

def cutBudget (n d : Nat) : Nat := n*n*40 + packedChecksBudget n d + 4

private theorem cutCheck_paid {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) :
    (cutCheck A D X).2 ≤ cutBudget n D.length :=
  Nat.add_le_add_right (Nat.add_le_add (incidence_paid A _)
    (MeasuredDirectDemandClosure.packedChecks_paid A D _)) _

private def arithmetic {n s : Nat} (w : Weights n) (factor : Nat)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction) : Bool × Nat :=
  let init := normalize mass
  let checks := (RetainedTapeInput.allPairs n).map (marginal w factor cut mass)
  (init.1 && checks.all Prod.fst,init.2+(checks.map Prod.snd).sum)

private theorem demands_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (demandsPrepared (prepareRows A w).1).1 = demands A w :=
  (RationalClippedThresholdDistance.demandsPrepared_value (rows A w)).trans
    (RationalClippedThresholdDistance.thresholdDemands_eq A w)

def check {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction) : Bool × Nat :=
  let table := prepareRows A w
  let pairs := demandsPrepared table.1
  let checked := List.ofFn (fun i => cutCheck A pairs.1 (cut i))
  let paid := arithmetic w factor cut mass
  (decide (s ≤ n*n+1) && checked.all Prod.fst && paid.1,
    table.2+pairs.2+(checked.map Prod.snd).sum+paid.2+4)

theorem check_value {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction) :
    (check A w factor cut mass).1 =
      RationalUpperFactorCertificate.check A w factor cut (fun i => massValue (mass i)) := by
  rw [← BinaryCertificateGuard.check_value]
  apply Bool.eq_iff_iff.mpr
  have cutsReady : ((List.ofFn fun i => cutCheck A (demands A w) (cut i)).all Prod.fst = true) ↔
      ∀ i, RationalExactEdgeOracle.checkDemandCut A (demands A w) (cut i) = true := by
    rw [List.all_eq_true]
    constructor
    · intro ready i
      rw [← cutCheck_value]
      exact ready _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro ready result member
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
      rw [cutCheck_value]
      exact ready i
  simp only [check,BinaryCertificateGuard.check,demands_value,arithmetic,cutsReady,
    Bool.and_eq_true,decide_eq_true_eq]
  tauto

def structuralBudget (n s width : Nat) : Nat :=
  (n*CachedDistanceTable.columnWork n width+n+1) +
    (n*n*(2048*(n*(width+2)+2)^2+7)+1) + s*cutBudget n (n*n)+4

theorem check_paid {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction) (width : Nat)
    (fit : ∀ u v : Fin n, StoredBounded w[u.val][v.val] width) :
    (check A w factor cut mass).2 ≤ (BinaryCertificateGuard.check A w factor cut mass).2 +
      structuralBudget n s width := by
  let D := (demandsPrepared (rows A w)).1
  have table := RationalClippedThresholdDistance.prepareRows_paid A w fit
  have pairs := RationalClippedThresholdDistance.demandsPrepared_paid (rows A w)
    (show 1 ≤ n*(width+2)+1 by omega) (RationalClippedThresholdDistance.preparedRows_width A w fit)
  have count : D.length ≤ n*n := RationalClippedThresholdDistance.demandsPrepared_length_le (rows A w)
  let scanned := List.ofFn (fun i => cutCheck A D (cut i))
  have each (r : Bool × Nat) (member : r ∈ scanned) : r.2 ≤ cutBudget n (n*n) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
    exact (cutCheck_paid A D (cut i)).trans (Nat.add_le_add_right
      (Nat.add_le_add_left (MeasuredDirectDemandClosure.packedChecksBudget_mono le_rfl count) _) _)
  have total := RawWeightedMasses.total_le_length_mul scanned (cutBudget n (n*n)) each
  have len : scanned.length = s := List.length_ofFn
  change (scanned.map Prod.snd).sum ≤ scanned.length*cutBudget n (n*n) at total
  rw [len] at total
  have pairsBound : (demandsPrepared (rows A w)).2 ≤
      n*n*(2048*(n*(width+2)+2)^2+7)+1 := by
    simpa only [Nat.add_assoc] using pairs
  change (prepareRows A w).2+(demandsPrepared (rows A w)).2+(scanned.map Prod.snd).sum+
    (arithmetic w factor cut mass).2+4 ≤
      (arithmetic w factor cut mass).2 + structuralBudget n s width
  unfold structuralBudget
  omega

theorem check_total_paid {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction) (width : Nat)
    (positive : 1 ≤ width) (factorFits : factor.bits.length ≤ width)
    (edgesFit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (massesFit : ∀ i, StoredBounded (mass i) width) :
    (check A w factor cut mass).2 ≤
      BinaryCertificateGuard.scalarBudget n s width + structuralBudget n s width :=
  (check_paid A w factor cut mass width (fun u v => edgesFit (u,v))).trans
    (Nat.add_le_add_right
      (BinaryCertificateGuard.check_scalar_paid A w factor cut mass width positive factorFits edgesFit massesFit) _)

open StoredCorridorCutMask (Mask toCut)

private def readFee {n : Nat} (addressed : Bool) (e : Edge n) : Nat :=
  if addressed then (MachineRowMajorMaskRead.locate e).2+7 else 7

private def read {n : Nat} (addressed : Bool) (mask : Mask n) (e : Edge n) : Bool × Nat :=
  if addressed then
    let position := MachineRowMajorMaskRead.locate e
    let cell := EncodedArrayStorage.readCallback mask position.1
    (cell.1,position.2+cell.2)
  else StoredCorridorCutMask.read mask e

private theorem read_value {n : Nat} (addressed : Bool) (mask : Mask n) (e : Edge n) :
    (read addressed mask e).1 = (StoredCorridorCutMask.read mask e).1 := by
  cases addressed <;> simp [read,MachineRowMajorMaskRead.locate_value,StoredCorridorCutMask.read]

private theorem read_fee {n : Nat} (addressed : Bool) (mask : Mask n) (e : Edge n) :
    (read addressed mask e).2 = readFee addressed e := by
  cases addressed <;> rfl

private def readCap (addressed : Bool) (n : Nat) : Nat :=
  if addressed then MachineRowMajorMaskRead.budget n+7 else 7

set_option maxRecDepth 4096 in
private theorem readFee_paid {n : Nat} (addressed : Bool) (e : Edge n) :
    readFee addressed e ≤ readCap addressed n := by
  cases addressed
  · simp [readFee,readCap]
  · have size : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    change (MachineRowMajorMaskRead.locate e).2+7 ≤ MachineRowMajorMaskRead.budget n+7
    exact Nat.add_le_add_right (MachineRowMajorMaskRead.locate_paid e size) 7


/-- Reshape the supplied stored mask by reading its cells directly. -/
private def toAdj {n : Nat} (addressed : Bool) (mask : Mask n) : Adjacency n × Nat :=
  MeasuredDirectDemandMask.table (fun s t => read addressed mask (s,t))

private theorem toAdj_value {n : Nat} (addressed : Bool) (mask : Mask n) :
    (toAdj addressed mask).1 = DirectDemandWire.mask (toCut mask) := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  have cell := MeasuredDirectDemandMask.table_cell (fun s t => read addressed mask (s,t)) ⟨i,hi⟩ ⟨j,hj⟩
  change (toAdj addressed mask).1[i][j] = (DirectDemandWire.mask (toCut mask))[i][j]
  rw [show (toAdj addressed mask).1[i][j] = (read addressed mask (⟨i,hi⟩,⟨j,hj⟩)).1 from cell]
  simp [DirectDemandWire.mask, StoredCorridorCutMask.mem_toCut, read_value]

private theorem toAdj_paid {n : Nat} (addressed : Bool) (mask : Mask n) :
    (toAdj addressed mask).2 ≤ MeasuredDirectDemandMask.tableBudget n (readCap addressed n) :=
  MeasuredDirectDemandMask.table_paid _ (fun i j => (read_fee addressed mask (i,j)).le.trans
    (readFee_paid addressed (i,j)))

private def packedCut {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (addressed : Bool) (mask : Mask n) : Bool × Nat :=
  let packed := toAdj addressed mask
  let edges := incidence A packed.1
  let closure := packedChecks A D packed.1
  (edges.1 && closure.1,edges.2+closure.2+4+packed.2)

private def withFee (result : Bool × Nat) (extra : Nat) : Bool × Nat :=
  (result.1,result.2+extra)

private theorem packedCut_eq {n : Nat} (A : Adjacency n) (D : List (Edge n)) (addressed : Bool) (mask : Mask n) :
    packedCut A D addressed mask = withFee (cutCheck A D (toCut mask)) (toAdj addressed mask).2 := by
  simp [packedCut,withFee,cutCheck,toAdj_value]

private def packedMargin {n s : Nat} (w : Weights n) (factor : Nat)
    (addressed : Bool) (masks : Fin s → Mask n) (mass : Fin s → Fraction) (e : Edge n) : Bool × Nat :=
  let entries := List.ofFn fun i =>
    let selected := read addressed (masks i) e
    (if selected.1 then mass i else BinaryRational.zero, selected.2)
  let total := BinaryFractionalRows.sum (entries.map Prod.fst)
  let cap := BinaryRational.mul ⟨factor.bits,[true],by decide⟩ w[e.1.val][e.2.val]
  let cmp := BinaryRational.le total.1 cap.1
  (cmp.1,total.2+cap.2+cmp.2+8+(entries.map Prod.snd).sum)

private theorem packedMargin_eq {n s : Nat} (w : Weights n) (factor : Nat)
    (addressed : Bool) (masks : Fin s → Mask n) (mass : Fin s → Fraction) (e : Edge n) :
    packedMargin w factor addressed masks mass e =
      withFee (marginal w factor (fun i => toCut (masks i)) mass e) (readFee addressed e*s) := by
  simp only [packedMargin,withFee,List.map_ofFn,Function.comp_def]
  have same : (List.ofFn fun i => if (read addressed (masks i) e).1 then mass i else BinaryRational.zero) =
      (List.ofFn fun i => if e ∈ toCut (masks i) then mass i else BinaryRational.zero) := by
    congr 1
    funext i
    simp [StoredCorridorCutMask.mem_toCut,read_value]
  rw [same]
  simp only [read_fee]
  have fee : (List.ofFn fun _ : Fin s => readFee addressed e).sum = readFee addressed e*s := by
    simp [Nat.mul_comm]
  rw [fee]
  rfl

private def extra {n s : Nat} (addressed : Bool) (masks : Fin s → Mask n) : Nat :=
  (List.ofFn fun i => (toAdj addressed (masks i)).2).sum +
    ((RetainedTapeInput.allPairs n).map (fun e => readFee addressed e*s)).sum

private theorem all_withFee {α : Type*} (xs : List α) (result : α → Bool × Nat) (fee : α → Nat) :
    (xs.map (fun a => withFee (result a) (fee a))).all Prod.fst =
      (xs.map result).all Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.all_cons,ih]
    rfl

private theorem sum_withFee {α : Type*} (xs : List α) (result : α → Bool × Nat) (fee : α → Nat) :
    ((xs.map (fun a => withFee (result a) (fee a))).map Prod.snd).sum =
      ((xs.map result).map Prod.snd).sum + (xs.map fee).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    dsimp only [withFee]
    omega

private def checkPackedUsing {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (addressed : Bool) (masks : Fin s → Mask n) (mass : Fin s → Fraction) : Bool × Nat :=
  let table := prepareRows A w
  let pairs := demandsPrepared table.1
  let checked := List.ofFn (fun i => packedCut A pairs.1 addressed (masks i))
  let init := normalize mass
  let paid := (RetainedTapeInput.allPairs n).map (packedMargin w factor addressed masks mass)
  (decide (s ≤ n*n+1) && checked.all Prod.fst && (init.1 && paid.all Prod.fst),
    table.2+pairs.2+(checked.map Prod.snd).sum+(init.2+(paid.map Prod.snd).sum)+4)

private theorem checkPackedUsing_eq {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (addressed : Bool) (masks : Fin s → Mask n) (mass : Fin s → Fraction) :
    checkPackedUsing A w factor addressed masks mass =
      withFee (check A w factor (fun i => toCut (masks i)) mass) (extra addressed masks) := by
  let D := (demandsPrepared (prepareRows A w).1).1
  let xs := RetainedTapeInput.allPairs n
  let cut : Fin s → Bool × Nat := fun i => cutCheck A D (toCut (masks i))
  let load : Fin s → Nat := fun i => (toAdj addressed (masks i)).2
  let marg : Edge n → Bool × Nat := marginal w factor (fun i => toCut (masks i)) mass
  have cutsMapped : (List.ofFn fun i => packedCut A D addressed (masks i)) = (List.finRange s).map (fun i => withFee (cut i) (load i)) := by
    simp [List.ofFn_eq_map,cut,load,packedCut_eq]
  have marginMapped : xs.map (packedMargin w factor addressed masks mass) = xs.map (fun e => withFee (marg e) (readFee addressed e*s)) := by
    simp [marg,packedMargin_eq]
  simp only [checkPackedUsing,check,arithmetic,withFee,extra]
  rw [show (List.ofFn fun i => packedCut A (demandsPrepared (prepareRows A w).1).1 addressed (masks i)) =
      (List.finRange s).map (fun i => withFee (cut i) (load i)) from cutsMapped, marginMapped,
    all_withFee,sum_withFee,all_withFee,sum_withFee]
  simp only [← List.ofFn_eq_map,cut,load,marg]
  apply Prod.ext
  · rfl
  · dsimp only [D,xs]
    omega

private def extraUsing (addressed : Bool) (n s : Nat) : Nat :=
  s*MeasuredDirectDemandMask.tableBudget n (readCap addressed n)+n*n*(readCap addressed n*s)

private theorem extra_paid {n s : Nat} (addressed : Bool) (masks : Fin s → Mask n) :
    extra addressed masks ≤ extraUsing addressed n s := by
  let fees := List.ofFn fun i => (toAdj addressed (masks i)).2
  have each : ∀ fee ∈ fees, fee ≤ MeasuredDirectDemandMask.tableBudget n (readCap addressed n) := by
    intro fee hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact toAdj_paid addressed (masks i)
  have paid := List.sum_le_length_nsmul fees _ each
  simp only [fees,List.length_ofFn,nsmul_eq_mul] at paid
  let reads := (RetainedTapeInput.allPairs n).map fun e => readFee addressed e*s
  have readsPaid := List.sum_le_length_nsmul reads (readCap addressed n*s) (by
    intro fee hs
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hs
    exact Nat.mul_le_mul_right _ (readFee_paid addressed e))
  have count : reads.length = n*n := by simp [reads,RetainedTapeInput.allPairs]
  simp only [count,nsmul_eq_mul] at readsPaid
  exact Nat.add_le_add paid readsPaid

def checkPacked {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) : Bool × Nat :=
  checkPackedUsing A w factor false masks mass

def extraMaskBudget (n s : Nat) : Nat := s*MeasuredDirectDemandMask.tableBudget n 7+n*n*(7*s)

theorem checkPacked_value {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) :
    (checkPacked A w factor masks mass).1 =
      (check A w factor (fun i => toCut (masks i)) mass).1 := by
  rw [checkPacked,checkPackedUsing_eq]
  rfl

theorem checkPacked_paid {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) :
    (checkPacked A w factor masks mass).2 ≤
      (check A w factor (fun i => toCut (masks i)) mass).2 + extraMaskBudget n s := by
  rw [checkPacked,checkPackedUsing_eq]
  exact Nat.add_le_add_left (extra_paid false masks) _

/-- Use the checked machine row-major arithmetic for each packed upper-mask read. -/
def checkAddressed {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) : Bool × Nat :=
  checkPackedUsing A w factor true masks mass

def addressedMaskBudget (n s : Nat) : Nat := extraUsing true n s

theorem checkAddressed_refines {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) :
    (checkAddressed A w factor masks mass).1 = (checkPacked A w factor masks mass).1 ∧
      (checkAddressed A w factor masks mass).2 ≤
        (checkPacked A w factor masks mass).2 + addressedMaskBudget n s := by
  rw [checkAddressed,checkPacked,checkPackedUsing_eq,checkPackedUsing_eq]
  have bound : extra true masks ≤ extra false masks + addressedMaskBudget n s :=
    (extra_paid true masks).trans (Nat.le_add_left _ _)
  constructor
  · simp only [withFee]
  · change (check A w factor (fun i => toCut (masks i)) mass).2 + extra true masks ≤
      (check A w factor (fun i => toCut (masks i)) mass).2 + extra false masks + addressedMaskBudget n s
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left bound _

end DirectedFlowCutGap.MeasuredUpperCertificateGuard
