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

end DirectedFlowCutGap.MeasuredUpperCertificateGuard
