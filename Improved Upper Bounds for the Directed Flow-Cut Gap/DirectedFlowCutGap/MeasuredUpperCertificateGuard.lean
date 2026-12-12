import DirectedFlowCutGap.PhysicalCertificateMaskReads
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

private def computeMarginAt (weight : Fraction) (factor : Nat)
    (entries : List (Fraction × Nat)) : Bool × Nat :=
  let total := BinaryFractionalRows.sum (entries.map Prod.fst)
  let cap := BinaryRational.mul ⟨factor.bits,[true],by decide⟩ weight
  let cmp := BinaryRational.le total.1 cap.1
  (cmp.1,total.2+cap.2+cmp.2+8+(entries.map Prod.snd).sum)

private def computeMargin {n : Nat} (w : Weights n) (factor : Nat) (e : Edge n)
    (entries : List (Fraction × Nat)) : Bool × Nat :=
  computeMarginAt w[e.1.val][e.2.val] factor entries

private def packedMargin {n s : Nat} (w : Weights n) (factor : Nat)
    (addressed : Bool) (masks : Fin s → Mask n) (mass : Fin s → Fraction) (e : Edge n) : Bool × Nat :=
  let entries := List.ofFn fun i =>
    let selected := read addressed (masks i) e
    (if selected.1 then mass i else BinaryRational.zero, selected.2)
  computeMargin w factor e entries

private theorem packedMargin_eq {n s : Nat} (w : Weights n) (factor : Nat)
    (addressed : Bool) (masks : Fin s → Mask n) (mass : Fin s → Fraction) (e : Edge n) :
    packedMargin w factor addressed masks mass e =
      withFee (marginal w factor (fun i => toCut (masks i)) mass e) (readFee addressed e*s) := by
  simp only [packedMargin,computeMargin,computeMarginAt,withFee,List.map_ofFn,Function.comp_def]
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


open PhysicalCertificateMaskReads (CachedMask prepareSupports readSupport reshapeSupport lookupBudget)

private def physicalCut {n s : Nat} (A : Adjacency n) (D : List (Edge n))
    (ready : Vector CachedMask s) (i : Fin s) : Bool × Nat :=
  let packed := reshapeSupport (n := n) ready i
  let edges := incidence A packed.1
  let closure := packedChecks A D packed.1
  (edges.1 && closure.1,edges.2+closure.2+4+packed.2)

private theorem physicalCut_refines {n s : Nat} (A : Adjacency n) (D : List (Edge n))
    (masks : Fin s → Mask n) (i : Fin s) (source : BinaryArithmetic.Bits) :
    (physicalCut A D (prepareSupports masks source).1 i).1 =
      (cutCheck A D (toCut (masks i))).1 ∧
    (physicalCut A D (prepareSupports masks source).1 i).2 ≤
      (cutCheck A D (toCut (masks i))).2+MeasuredDirectDemandMask.tableBudget n (lookupBudget n 1+4) := by
  obtain ⟨view,paid⟩ := PhysicalCertificateMaskReads.reshapeSupport_spec masks source i
  unfold physicalCut cutCheck
  dsimp only
  rw [view]
  exact ⟨rfl,Nat.add_le_add_left paid _⟩


private def physicalEntries {n s : Nat}
    (ready : Vector CachedMask s) (mass : Fin s → Fraction) (e : Edge n) : List (Fraction × Nat) :=
  List.ofFn fun i =>
    let selected := readSupport ready i e
    (if selected.1 then mass i else BinaryRational.zero,selected.2)

private def physicalMargin {n s : Nat} (w : Weights n) (factor : Nat)
    (ready : Vector CachedMask s) (mass : Fin s → Fraction) (e : Edge n) : Bool × Nat :=
  computeMargin w factor e (physicalEntries ready mass e)

set_option maxHeartbeats 800000 in
private theorem physicalMargin_refines {n s : Nat} (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) (e : Edge n) (source : BinaryArithmetic.Bits) :
    (physicalMargin w factor (prepareSupports masks source).1 mass e).1 =
      (marginal w factor (fun i => toCut (masks i)) mass e).1 ∧
    (physicalMargin w factor (prepareSupports masks source).1 mass e).2 ≤
      (marginal w factor (fun i => toCut (masks i)) mass e).2+s*(lookupBudget n 1+4) := by
  let read := fun i : Fin s => readSupport (prepareSupports masks source).1 i e
  let result := physicalMargin w factor (prepareSupports masks source).1 mass e
  let previous := marginal w factor (fun i => toCut (masks i)) mass e
  let fees := List.ofFn fun i => (read i).2
  have sameFn : (fun i : Fin s => if (read i).1 then mass i else BinaryRational.zero) =
      (fun i : Fin s => if e ∈ toCut (masks i) then mass i else BinaryRational.zero) := by
    funext i
    have flag : (read i).1 = (StoredCorridorCutMask.read (masks i) e).1 :=
      (PhysicalCertificateMaskReads.readSupport_spec masks source i e).1
    exact if_congr ((Iff.of_eq (congrArg (fun b : Bool => b = true) flag)).trans
      (StoredCorridorCutMask.mem_toCut (masks i) e).symm) rfl rfl
  have same := congrArg (List.ofFn (n := s)) sameFn
  have paidEach : ∀ fee ∈ fees, fee ≤ lookupBudget n 1+4 := by
    intro fee member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
    exact (PhysicalCertificateMaskReads.readSupport_spec masks source i e).2
  have paid := List.sum_le_length_nsmul fees _ paidEach
  simp only [fees,List.length_ofFn,nsmul_eq_mul] at paid
  have equal : result = withFee previous fees.sum := by
    simp only [result,physicalMargin,physicalEntries,computeMargin,computeMarginAt,List.map_ofFn,Function.comp_def]
    rw [show (List.ofFn fun i => if (readSupport (prepareSupports masks source).1 i e).1
      then mass i else BinaryRational.zero) = _ from same]
    rfl
  change result.1 = previous.1 ∧ result.2 ≤ previous.2 + _
  rw [equal]
  exact ⟨rfl,Nat.add_le_add_left paid _⟩


private theorem scan_refines {α : Type*} (indices : List α) (new old : α → Bool × Nat) (cap : Nat)
    (each : ∀ i, (new i).1 = (old i).1 ∧ (new i).2 ≤ (old i).2+cap) :
    (indices.map new).all Prod.fst = (indices.map old).all Prod.fst ∧
      ((indices.map new).map Prod.snd).sum ≤ ((indices.map old).map Prod.snd).sum+indices.length*cap := by
  induction indices with
  | nil => simp
  | cons i rest ih =>
    have first := each i
    constructor
    · simp only [List.map_cons,List.all_cons,first.1,ih.1]
    · simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      have bound := first.2
      have later := ih.2
      omega

private def checkPhysicalWithCut {n s : Nat}
    (masks : Fin s → Mask n) (init : Bool × Nat) (source : BinaryArithmetic.Bits)
    (cut : Vector CachedMask s → Fin s → Bool × Nat) (margin : Vector CachedMask s → Edge n → Bool × Nat) : Bool × Nat :=
  let ready := prepareSupports masks source
  let checked := (List.finRange s).map (cut ready.1)
  let paid := (RetainedTapeInput.allPairs n).map (margin ready.1)
  (decide (s ≤ n*n+1) && checked.all Prod.fst && (init.1 && paid.all Prod.fst),
    ready.2+(checked.map Prod.snd).sum+(init.2+(paid.map Prod.snd).sum)+4)

private def checkPhysicalUsingDemands {n s : Nat} (A : Adjacency n) (demands : List (Edge n))
    (masks : Fin s → Mask n) (init : Bool × Nat) (source : BinaryArithmetic.Bits)
    (margin : Vector CachedMask s → Edge n → Bool × Nat) : Bool × Nat :=
  checkPhysicalWithCut masks init source (physicalCut A demands) margin

private def checkPhysicalUsingMargin {n s : Nat} (A : Adjacency n) (w : Weights n)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) (source : BinaryArithmetic.Bits)
    (margin : Vector CachedMask s → Edge n → Bool × Nat) : Bool × Nat :=
  let table := prepareRows A w
  let pairs := demandsPrepared table.1
  withFee (checkPhysicalUsingDemands A pairs.1 masks (normalize mass) source margin) (table.2+pairs.2)

/-- Install the entire upper support once and use physical reads for incidence and marginal checks. -/
def checkPhysical {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) (source : BinaryArithmetic.Bits) : Bool × Nat :=
  checkPhysicalUsingMargin A w masks mass source (fun ready => physicalMargin w factor ready mass)

private def physicalMarginWithWeight {n s : Nat} (factor : Nat) (ready : Vector CachedMask s)
    (mass : Fin s → Fraction) (read : Edge n → Fraction × Nat) (e : Edge n) : Bool × Nat :=
  let observed := read e
  withFee (computeMarginAt observed.1 factor (physicalEntries ready mass e)) observed.2

/-- Use the original weight cache for the cap of each upper marginal. -/
def checkPhysicalWeights {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) (source : BinaryArithmetic.Bits)
    (read : Edge n → Fraction × Nat) : Bool × Nat :=
  checkPhysicalUsingMargin A w masks mass source (fun ready => physicalMarginWithWeight factor ready mass read)

/-- Reuse a shared demand computation. Only the upper checks are charged here. -/
def checkPhysicalWeightsOn {n s : Nat} (A : Adjacency n) (demands : List (Edge n)) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) (source : BinaryArithmetic.Bits)
    (read : Edge n → Fraction × Nat) : Bool × Nat :=
  checkPhysicalUsingDemands A demands masks (normalize mass) source (fun ready => physicalMarginWithWeight factor ready mass read)

theorem checkPhysicalWeights_eq {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) (source : BinaryArithmetic.Bits)
    (read : Edge n → Fraction × Nat) :
    let table := prepareRows A w
    let demands := demandsPrepared table.1
    let checked := checkPhysicalWeightsOn A demands.1 factor masks mass source read
    checkPhysicalWeights A w factor masks mass source read =
      (checked.1,checked.2+table.2+demands.2) := by
  simp only [checkPhysicalWeights,checkPhysicalUsingMargin,checkPhysicalWeightsOn,withFee,Nat.add_assoc]

theorem checkPhysicalWeights_refines {n s cap : Nat}
    (A : Adjacency n) (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) (source : BinaryArithmetic.Bits)
    (read : Edge n → Fraction × Nat)
    (same : ∀ e, (read e).1 = w[e.1.val][e.2.val]) (paid : ∀ e, (read e).2 ≤ cap) :
    (checkPhysicalWeights A w factor masks mass source read).1 =
      (checkPhysical A w factor masks mass source).1 ∧
    (checkPhysicalWeights A w factor masks mass source read).2 ≤
      (checkPhysical A w factor masks mass source).2 + n*n*cap := by
  let ready := (prepareSupports masks source).1
  let indices := RetainedTapeInput.allPairs n
  have scans := scan_refines indices (physicalMarginWithWeight factor ready mass read)
    (physicalMargin w factor ready mass) cap (fun e => by
      simp only [physicalMarginWithWeight, same e, withFee, physicalMargin, computeMargin]
      exact ⟨True.intro, Nat.add_le_add_left (paid e) _⟩)
  have length : indices.length = n*n := by simp [indices,RetainedTapeInput.allPairs]
  rw [length] at scans
  unfold checkPhysicalWeights checkPhysical checkPhysicalUsingMargin checkPhysicalUsingDemands checkPhysicalWithCut withFee
  dsimp only
  constructor
  · rw [scans.1]
  · have budget := scans.2
    dsimp only [ready,indices] at budget
    omega

def physicalUpperBudget (n s : Nat) : Nat :=
  PhysicalCertificateMaskReads.supportPrepareBudget n s +
    s*MeasuredDirectDemandMask.tableBudget n (lookupBudget n 1+4)+n*n*(s*(lookupBudget n 1+4))

set_option maxHeartbeats 800000 in
theorem checkPhysical_refines {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) (source : BinaryArithmetic.Bits) :
    (checkPhysical A w factor masks mass source).1 = (check A w factor (fun i => toCut (masks i)) mass).1 ∧
    (checkPhysical A w factor masks mass source).2 ≤
      (check A w factor (fun i => toCut (masks i)) mass).2+physicalUpperBudget n s := by
  let ready := prepareSupports masks source
  let D := (demandsPrepared (prepareRows A w).1).1
  let xs := RetainedTapeInput.allPairs n
  let cut : Fin s → Bool × Nat := fun i => cutCheck A D (toCut (masks i))
  let oldMargin : Edge n → Bool × Nat := marginal w factor (fun i => toCut (masks i)) mass
  have cuts := scan_refines (List.finRange s) (physicalCut A D ready.1) cut
    (MeasuredDirectDemandMask.tableBudget n (lookupBudget n 1+4))
    (fun i => physicalCut_refines A D masks i source)
  have margins := scan_refines xs (physicalMargin w factor ready.1 mass) oldMargin
    (s*(lookupBudget n 1+4)) (fun e => physicalMargin_refines w factor masks mass e source)
  have setup := PhysicalCertificateMaskReads.prepareSupports_paid masks source
  have pairs : xs.length = n*n := by simp [xs,RetainedTapeInput.allPairs]
  unfold checkPhysical checkPhysicalUsingMargin checkPhysicalUsingDemands checkPhysicalWithCut withFee check arithmetic physicalUpperBudget
  dsimp only
  simp only [List.ofFn_eq_map]
  change (decide (s ≤ n*n+1) && ((List.finRange s).map (physicalCut A D ready.1)).all Prod.fst &&
      ((normalize mass).1 && (xs.map (physicalMargin w factor ready.1 mass)).all Prod.fst)) =
    (decide (s ≤ n*n+1) && ((List.finRange s).map cut).all Prod.fst &&
      ((normalize mass).1 && (xs.map oldMargin).all Prod.fst)) ∧ _
  constructor
  · rw [cuts.1,margins.1]
  · have a := cuts.2
    have b := margins.2
    rw [List.length_finRange] at a
    rw [pairs] at b
    dsimp only [ready,D,cut,oldMargin,xs] at a b ⊢
    omega


theorem checkPhysical_packed {n s : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) (source : BinaryArithmetic.Bits) :
    (checkPhysical A w factor masks mass source).1 = (checkPacked A w factor masks mass).1 ∧
    (checkPhysical A w factor masks mass source).2 ≤
      (checkPacked A w factor masks mass).2+physicalUpperBudget n s := by
  obtain ⟨same,paid⟩ := checkPhysical_refines A w factor masks mass source
  have baseLe : (check A w factor (fun i => toCut (masks i)) mass).2 ≤
      (checkPacked A w factor masks mass).2 := by
    rw [checkPacked,checkPackedUsing_eq]
    exact Nat.le_add_right _ _
  exact ⟨same.trans (checkPacked_value A w factor masks mass).symm,
    paid.trans (Nat.add_le_add_right baseLe _)⟩

private def readMassEntries {n s : Nat} (ready : Vector CachedMask s)
    (readMass : Fin s → Fraction × Nat) (e : Edge n) : List (Fraction × Nat) :=
  List.ofFn fun i =>
    let flag := readSupport ready i e
    if flag.1 then
      let mass := readMass i
      (mass.1,flag.2+mass.2)
    else (BinaryRational.zero,flag.2)

private theorem readMassEntries_refines {n s cap : Nat} (ready : Vector CachedMask s)
    (readMass : Fin s → Fraction × Nat) (mass : Fin s → Fraction) (e : Edge n)
    (same : ∀ i, (readMass i).1 = mass i) (paid : ∀ i, (readMass i).2 ≤ cap) :
    ((readMassEntries ready readMass e).map Prod.fst) = (physicalEntries ready mass e).map Prod.fst ∧
      ((readMassEntries ready readMass e).map Prod.snd).sum ≤
        ((physicalEntries ready mass e).map Prod.snd).sum+s*cap := by
  let old (i : Fin s) := (readSupport ready i e).2
  let extra (i : Fin s) := if (readSupport ready i e).1 then (readMass i).2 else 0
  have values (i : Fin s) :
      (if (readSupport ready i e).1 then
          ((readMass i).1, (readSupport ready i e).2+(readMass i).2)
        else (BinaryRational.zero,(readSupport ready i e).2)).1 =
        (if (readSupport ready i e).1 then mass i else BinaryRational.zero) := by
    split <;> simp_all only
  have fees (i : Fin s) :
      (if (readSupport ready i e).1 then
          ((readMass i).1, (readSupport ready i e).2+(readMass i).2)
        else (BinaryRational.zero,(readSupport ready i e).2)).2 = old i+extra i := by
    unfold old extra
    split <;> simp_all only [Nat.add_zero]
  constructor
  · simp only [readMassEntries,physicalEntries,List.map_ofFn,Function.comp_def]
    exact congrArg List.ofFn (funext values)
  · simp only [readMassEntries,physicalEntries,List.map_ofFn,Function.comp_def]
    rw [show (List.ofFn fun i => (if (readSupport ready i e).1 then
        ((readMass i).1, (readSupport ready i e).2+(readMass i).2)
      else (BinaryRational.zero,(readSupport ready i e).2)).2) = List.ofFn (fun i => old i+extra i)
      from congrArg List.ofFn (funext fees)]
    rw [List.sum_ofFn,List.sum_ofFn,Finset.sum_add_distrib]
    apply Nat.add_le_add_left
    have bounded (i : Fin s) : extra i ≤ cap := by
      unfold extra
      split
      · exact paid i
      · exact Nat.zero_le _
    exact (Finset.sum_le_sum (fun i _ => bounded i)).trans_eq (by simp)

private def physicalMarginWithMasses {n s : Nat} (factor : Nat) (ready : Vector CachedMask s)
    (readMass : Fin s → Fraction × Nat) (readWeight : Edge n → Fraction × Nat) (e : Edge n) : Bool × Nat :=
  let weight := readWeight e
  withFee (computeMarginAt weight.1 factor (readMassEntries ready readMass e)) weight.2

private theorem physicalMarginWithMasses_refines {n s cap : Nat} (factor : Nat) (ready : Vector CachedMask s)
    (readMass : Fin s → Fraction × Nat) (mass : Fin s → Fraction)
    (readWeight : Edge n → Fraction × Nat) (e : Edge n)
    (same : ∀ i, (readMass i).1 = mass i) (paid : ∀ i, (readMass i).2 ≤ cap) :
    (physicalMarginWithMasses factor ready readMass readWeight e).1 =
      (physicalMarginWithWeight factor ready mass readWeight e).1 ∧
    (physicalMarginWithMasses factor ready readMass readWeight e).2 ≤
      (physicalMarginWithWeight factor ready mass readWeight e).2+s*cap := by
  obtain ⟨value,fee⟩ := readMassEntries_refines ready readMass mass e same paid
  unfold physicalMarginWithMasses physicalMarginWithWeight withFee computeMarginAt
  dsimp only
  rw [value]
  exact ⟨rfl,by omega⟩

private def normalizeWithMasses {s : Nat} (read : Fin s → Fraction × Nat) : Bool × Nat :=
  let inputs := Vector.ofFn read
  let tested := normalize (fun i => (inputs.get i).1)
  withFee tested (((inputs.toList.map Prod.snd).sum)+3*s+2)

private theorem normalizeWithMasses_refines {s cap : Nat}
    (read : Fin s → Fraction × Nat) (mass : Fin s → Fraction)
    (same : ∀ i, (read i).1 = mass i) (paid : ∀ i, (read i).2 ≤ cap) :
    (normalizeWithMasses read).1 = (normalize mass).1 ∧
    (normalizeWithMasses read).2 ≤ (normalize mass).2+(s*(cap+3)+2) := by
  have values : (fun i : Fin s => ((Vector.ofFn read).get i).1) = mass := by
    funext i
    simpa only [Vector.get_ofFn] using same i
  unfold normalizeWithMasses withFee
  dsimp only
  rw [values]
  have each (x) (seen : x ∈ (List.ofFn read).map Prod.snd) : x ≤ cap := by
    obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp seen
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact paid i
  have total := List.sum_le_length_nsmul ((List.ofFn read).map Prod.snd) _ each
  simp only [List.length_map,List.length_ofFn,nsmul_eq_mul] at total
  change ((List.ofFn read).map Prod.snd).sum ≤ s*cap at total
  simp only [Vector.toList_ofFn,Nat.mul_add,Nat.mul_comm s 3]
  exact ⟨True.intro,by omega⟩

/-- Use cached mass fields for upper normalization and reached marginals. -/
def checkPhysicalWeightsAndMassesOn {n s : Nat} (A : Adjacency n) (demands : List (Edge n)) (factor : Nat)
    (masks : Fin s → Mask n) (source : BinaryArithmetic.Bits)
    (readWeight : Edge n → Fraction × Nat) (readMass : Fin s → Fraction × Nat) : Bool × Nat :=
  checkPhysicalUsingDemands A demands masks (normalizeWithMasses readMass) source
    (fun ready => physicalMarginWithMasses factor ready readMass readWeight)

theorem checkPhysicalWeightsAndMassesOn_refines {n s cap : Nat}
    (A : Adjacency n) (demands : List (Edge n)) (factor : Nat)
    (masks : Fin s → Mask n) (mass : Fin s → Fraction) (source : BinaryArithmetic.Bits)
    (readWeight : Edge n → Fraction × Nat) (readMass : Fin s → Fraction × Nat)
    (same : ∀ i, (readMass i).1 = mass i) (paid : ∀ i, (readMass i).2 ≤ cap) :
    (checkPhysicalWeightsAndMassesOn A demands factor masks source readWeight readMass).1 =
      (checkPhysicalWeightsOn A demands factor masks mass source readWeight).1 ∧
    (checkPhysicalWeightsAndMassesOn A demands factor masks source readWeight readMass).2 ≤
      (checkPhysicalWeightsOn A demands factor masks mass source readWeight).2 +
        (s*(cap+3)+2+n*n*(s*cap)) := by
  let ready := (prepareSupports masks source).1
  let indices := RetainedTapeInput.allPairs n
  have scans := scan_refines indices (physicalMarginWithMasses factor ready readMass readWeight)
    (physicalMarginWithWeight factor ready mass readWeight) (s*cap)
    (fun e => physicalMarginWithMasses_refines factor ready readMass mass readWeight e same paid)
  have length : indices.length = n*n := by simp [indices,RetainedTapeInput.allPairs]
  rw [length] at scans
  have normalized := normalizeWithMasses_refines readMass mass same paid
  unfold checkPhysicalWeightsAndMassesOn checkPhysicalWeightsOn checkPhysicalUsingDemands checkPhysicalWithCut
  dsimp only
  constructor
  · rw [normalized.1,scans.1]
  · have measured := scans.2
    have check := normalized.2
    dsimp only [ready,indices] at measured
    omega

private def incidenceRead {n : Nat} (graphRead cutRead : Edge n → Bool × Nat)
    (e : Edge n) : Bool × Nat :=
  let present := graphRead e
  let removed := cutRead e
  (!removed.1 || present.1,present.2+removed.2+4)

private def incidenceFromFlags {n : Nat} (graphRead cutRead : Edge n → Bool × Nat) : Bool × Nat :=
  let scanned := (RetainedTapeInput.allPairs n).map (incidenceRead graphRead cutRead)
  (scanned.all Prod.fst,(scanned.map Prod.snd).sum)

private def addIncidence (state entry : Bool × Nat) : Bool × Nat :=
  (state.1 && entry.1,state.2+entry.2)

private theorem fold_incidence {α : Type} (read : α → Bool × Nat) (indices : List α)
    (state : Bool × Nat) :
    indices.foldl (fun sum i => addIncidence sum (read i)) state =
      (state.1 && (indices.map read).all Prod.fst,state.2+((indices.map read).map Prod.snd).sum) := by
  induction indices generalizing state with
  | nil => simp
  | cons next rest ih =>
    rw [List.foldl_cons,ih]
    simp only [addIncidence,List.map_cons,List.all_cons,List.sum_cons,Bool.and_assoc,Nat.add_assoc]

private def incidenceStream {n : Nat} (graphRead cutRead : Edge n → Bool × Nat) : Bool × Nat :=
  let labels := List.finRange n
  labels.foldl (fun state s =>
    labels.foldl (fun subtotal t => addIncidence subtotal (incidenceRead graphRead cutRead (s,t))) state)
      (true,0)

@[csimp] theorem incidenceFromFlags_compiler_eq : @incidenceFromFlags = @incidenceStream := by
  funext n graphRead cutRead
  unfold incidenceFromFlags
  have folded := fold_incidence (incidenceRead graphRead cutRead) (RetainedTapeInput.allPairs n) (true,0)
  simpa only [← ActiveDemandListProgram.all_pairs,RetainedMassTableProgram.pairOrder,List.product,
    List.foldl_flatMap,List.foldl_map,incidenceStream,Bool.true_and,Nat.zero_add] using folded.symm

private theorem incidenceFromFlags_refines {n graphCap cutCap : Nat}
    (A removed : Adjacency n) (graphRead cutRead : Edge n → Bool × Nat)
    (graphValue : ∀ e, (graphRead e).1 = A[e.1.val][e.2.val])
    (cutValue : ∀ e, (cutRead e).1 = removed[e.1.val][e.2.val])
    (graphPaid : ∀ e, (graphRead e).2 ≤ graphCap) (cutPaid : ∀ e, (cutRead e).2 ≤ cutCap) :
    (incidenceFromFlags graphRead cutRead).1 = (incidence A removed).1 ∧
    (incidenceFromFlags graphRead cutRead).2 ≤ (incidence A removed).2+n*n*(graphCap+cutCap+4) := by
  let indices := RetainedTapeInput.allPairs n
  let cell := fun e : Edge n =>
    (!(cutRead e).1 || (graphRead e).1,(graphRead e).2+(cutRead e).2+4)
  have each (e : Edge n) :
      (cell e).1 = (incidenceCell A removed e).1 ∧
        (cell e).2 ≤ (incidenceCell A removed e).2+(graphCap+cutCap+4) := by
    have sameGraph : (graphRead e).1 = (adjacent A e.1 e.2).1 := graphValue e
    have sameCut : (cutRead e).1 = (adjacent removed e.1 e.2).1 := cutValue e
    have spent := Nat.add_le_add_right (Nat.add_le_add (graphPaid e) (cutPaid e)) 4
    constructor
    · simp only [cell,incidenceCell,sameGraph,sameCut]
    · exact spent.trans (Nat.le_add_left _ _)
  have both := scan_refines indices cell (incidenceCell A removed) _ each
  have count : indices.length = n*n := by simp [indices,RetainedTapeInput.allPairs]
  rw [count] at both
  exact both

private def physicalCutFromFlags {n s : Nat} (D : List (Edge n)) (graphRead : Edge n → Bool × Nat)
    (ready : Vector CachedMask s) (i : Fin s) : Bool × Nat :=
  let cutRead := readSupport (n := n) ready i
  let edges := incidenceFromFlags graphRead cutRead
  if edges.1 then
    let closed := MeasuredDirectDemandClosure.packedChecksFromFlags D graphRead cutRead
    (closed.1,edges.2+closed.2+4)
  else (false,edges.2+4)

/-- An incidence failure returns without entering the residual closure,
and preserves the eager check's Boolean result on every input. -/
private theorem physicalCutFromFlags_eager {n s : Nat} (D : List (Edge n))
    (graphRead : Edge n → Bool × Nat) (ready : Vector CachedMask s) (i : Fin s) :
    let cutRead := readSupport (n := n) ready i
    let edges := incidenceFromFlags graphRead cutRead
    let closed := MeasuredDirectDemandClosure.packedChecksFromFlags D graphRead cutRead
    let reached := physicalCutFromFlags D graphRead ready i
    reached.1 = (edges.1 && closed.1) ∧ reached.2 ≤ edges.2+closed.2+4 ∧
      (edges.1 = false → reached.2 = edges.2+4) := by
  dsimp only
  unfold physicalCutFromFlags
  dsimp only
  cases (incidenceFromFlags graphRead (readSupport (n := n) ready i)).1 <;> simp

def cachedCutBudget {R : Type*} [Semiring R] (n graphCap cutCap : R) : R :=
  n*n*(graphCap+cutCap+4)+MeasuredDirectDemandClosure.residualReadBudget n graphCap cutCap

private theorem physicalCutFromFlags_refines {n s graphCap : Nat}
    (A : Adjacency n) (D : List (Edge n)) (graphRead : Edge n → Bool × Nat)
    (masks : Fin s → Mask n) (source : BinaryArithmetic.Bits) (i : Fin s)
    (graphValue : ∀ e, (graphRead e).1 = A[e.1.val][e.2.val])
    (graphPaid : ∀ e, (graphRead e).2 ≤ graphCap) :
    (physicalCutFromFlags D graphRead (prepareSupports masks source).1 i).1 =
      (physicalCut A D (prepareSupports masks source).1 i).1 ∧
    (physicalCutFromFlags D graphRead (prepareSupports masks source).1 i).2 ≤
      (physicalCut A D (prepareSupports masks source).1 i).2+cachedCutBudget n graphCap (lookupBudget n 1+4) := by
  let ready := (prepareSupports masks source).1
  let cutRead := readSupport (n := n) ready i
  let old := (reshapeSupport (n := n) ready i).1
  have cutValue (e : Edge n) : (cutRead e).1 = old[e.1.val][e.2.val] :=
    (MeasuredDirectDemandMask.table_cell (fun u v => cutRead (u,v)) e.1 e.2).symm
  have cutPaid (e : Edge n) : (cutRead e).2 ≤ lookupBudget n 1+4 :=
    (PhysicalCertificateMaskReads.readSupport_spec masks source i e).2
  have incidence := incidenceFromFlags_refines A old graphRead cutRead graphValue cutValue graphPaid cutPaid
  have closed := MeasuredDirectDemandClosure.packedChecksFromFlags_refines A old D graphRead cutRead
    graphValue cutValue graphPaid cutPaid
  have eager := physicalCutFromFlags_eager D graphRead ready i
  unfold physicalCut cachedCutBudget
  dsimp only [ready,cutRead,old] at incidence closed eager ⊢
  constructor
  · rw [eager.1,incidence.1,closed.1]
  · have a := incidence.2
    have b := closed.2
    have paid := eager.2.1
    omega

/-- Check upper incidence and closure directly from the existing graph and
support caches, along with the same addressed marginal calculations. -/
def checkPhysicalFromFlagsOn {n s : Nat} (D : List (Edge n)) (factor : Nat)
    (masks : Fin s → Mask n) (source : BinaryArithmetic.Bits)
    (graphRead : Edge n → Bool × Nat) (weight : Edge n → Fraction × Nat)
    (mass : Fin s → Fraction × Nat) : Bool × Nat :=
  checkPhysicalWithCut masks (normalizeWithMasses mass) source (physicalCutFromFlags D graphRead)
    (fun ready => physicalMarginWithMasses factor ready mass weight)

theorem checkPhysicalFromFlagsOn_refines {n s graphCap : Nat}
    (A : Adjacency n) (D : List (Edge n)) (factor : Nat)
    (masks : Fin s → Mask n) (source : BinaryArithmetic.Bits)
    (graphRead : Edge n → Bool × Nat) (weight : Edge n → Fraction × Nat) (mass : Fin s → Fraction × Nat)
    (graphValue : ∀ e, (graphRead e).1 = A[e.1.val][e.2.val])
    (graphPaid : ∀ e, (graphRead e).2 ≤ graphCap) :
    (checkPhysicalFromFlagsOn D factor masks source graphRead weight mass).1 =
      (checkPhysicalWeightsAndMassesOn A D factor masks source weight mass).1 ∧
    (checkPhysicalFromFlagsOn D factor masks source graphRead weight mass).2 ≤
      (checkPhysicalWeightsAndMassesOn A D factor masks source weight mass).2+
        s*cachedCutBudget n graphCap (lookupBudget n 1+4) := by
  let ready := (prepareSupports masks source).1
  have compared := scan_refines (List.finRange s) (physicalCutFromFlags D graphRead ready)
    (physicalCut A D ready) (cachedCutBudget n graphCap (lookupBudget n 1+4))
    (fun i => physicalCutFromFlags_refines A D graphRead masks source i graphValue graphPaid)
  unfold checkPhysicalFromFlagsOn checkPhysicalWeightsAndMassesOn checkPhysicalUsingDemands checkPhysicalWithCut
  dsimp only
  constructor
  · rw [compared.1]
  · have paid := compared.2
    simp only [List.length_finRange] at paid
    dsimp only [ready] at paid
    omega

end DirectedFlowCutGap.MeasuredUpperCertificateGuard
