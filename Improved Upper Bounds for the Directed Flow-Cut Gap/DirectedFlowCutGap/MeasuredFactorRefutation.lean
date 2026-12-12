import DirectedFlowCutGap.PhysicalRefutationMasks
import DirectedFlowCutGap.EdgeFactorRefutation
import DirectedFlowCutGap.MeasuredUpperCertificateGuard

/-! Verify a supplied predecessor refutation with binary price arithmetic and
charged reachability. The cost bound is in the size of the supplied tree. -/
namespace DirectedFlowCutGap.MeasuredFactorRefutation

open scoped BigOperators
open BinaryCertificateGuard (massValue)
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryRational (Fraction StoredBounded decode)
open BinaryFractionalRows (sum)
open RationalEdgeThresholds (Weights demands weights)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalEdgeDecomposition (Good)
open EdgeFactorRefutation (Proof)
open MeasuredDirectDemandClosure (packedChecks packedChecksBudget)
open RationalClippedThresholdDistance (rows prepareRows demandsPrepared)

private def natural (k : Nat) : Fraction := ⟨k.bits,[true],by decide⟩

private theorem natural_value (k : Nat) : massValue (natural k) = k := by
  have code : decode (natural k) = RawNonnegativeRational.Code.ofNat k := by
    change { num := BinaryArithmetic.value k.bits, den := BinaryArithmetic.value [true], positive_den := _ } =
      RawNonnegativeRational.Code.ofNat k
    rw [BinaryArithmetic.value_bits]
    rfl
  simp [massValue,code]

private theorem sum_value (xs : List Fraction) :
    massValue (sum xs).1 = (xs.map massValue).sum := by
  change FractionalCoverRawCore.rational (decode (sum xs).1) =
    (xs.map (fun x => FractionalCoverRawCore.rational (decode x))).sum
  simp only [BinaryFractionalRows.sum_decode,FractionalCoverRawCore.rational_sum,List.map_map,Function.comp_def]

private theorem mul_value (a b : Fraction) :
    massValue (BinaryRational.mul a b).1 = massValue a * massValue b := by
  simp only [massValue,BinaryRational.mul_decode,FractionalCoverRawCore.rational_mul]

private def ordered {n : Nat} (C : Finset (Edge n)) : List (Edge n) :=
  (RetainedTapeInput.allPairs n).filter fun e => decide (e ∈ C)

private theorem ordered_sum {n : Nat} (C : Finset (Edge n)) (f : Edge n → ℚ) :
    ((ordered C).map f).sum = ∑ e ∈ C, f e := by
  have set_eq : (ordered C).toFinset = C := by
    ext e
    simp [ordered,RetainedTapeInput.mem_allPairs]
  have unique : (ordered C).Nodup := (RetainedTapeInput.allPairs_nodup n).filter _
  rw [← List.sum_toFinset f unique,set_eq]

private def priceCost {n : Nat} (p : Edge n → Fraction) (C : Finset (Edge n)) : Fraction × Nat :=
  sum ((ordered C).map p)

private theorem priceCost_value {n : Nat} (p : Edge n → Fraction) (C : Finset (Edge n)) :
    massValue (priceCost p C).1 = EdgeFactorRefutation.cost (massValue ∘ p) C := by
  rw [priceCost,sum_value,List.map_map,ordered_sum,EdgeFactorRefutation.cost]

private def products {n : Nat} (A : Adjacency n) (w : Weights n) (p : Edge n → Fraction) :
    List (Fraction × Nat) :=
  (ordered (arcSet A)).map fun e => BinaryRational.mul (p e) w[e.1.val][e.2.val]

private def priceBudget {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (p : Edge n → Fraction) :
    Fraction × Nat :=
  let entries := products A w p
  let total := sum (entries.map Prod.fst)
  let result := BinaryRational.mul (natural k) total.1
  (result.1,(entries.map Prod.snd).sum+total.2+result.2+4)

private theorem priceBudget_value {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (p : Edge n → Fraction) :
    massValue (priceBudget A w k p).1 = EdgeFactorRefutation.budget A w k (massValue ∘ p) := by
  simp only [priceBudget,mul_value,natural_value,sum_value,products,List.map_map,
    EdgeFactorRefutation.budget,ordered_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  exact mul_value (p e) w[e.1.val][e.2.val]

private def branch {n : Nat} (A : Adjacency n) (D : List (Edge n)) (p : Edge n → Fraction)
    (limit : Fraction) : Finset (Edge n) → Finset (Edge n) → Proof n → Bool × Nat
  | required, _, .expensive =>
    let total := priceCost p required
    let compare := BinaryRational.le total.1 limit
    (!compare.1,total.2+compare.2+4)
  | _, allowed, .impossible =>
    let cut := packedChecks A D (DirectDemandWire.mask allowed)
    (!cut.1,cut.2+4)
  | required, allowed, .split arc included excluded =>
    if arc ∈ allowed ∧ arc ∉ required then
      let yes := branch A D p limit (insert arc required) allowed included
      if yes.1 then
        let no := branch A D p limit required (allowed.erase arc) excluded
        (no.1,yes.2+no.2+4)
      else (false,yes.2+4)
    else (false,4)

private theorem branch_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (p : Edge n → Fraction) (limit : Fraction) (tree : Proof n)
    (required allowed : Finset (Edge n)) (actual : allowed ⊆ graphEdges (graph A)) :
    (branch A (demands A w) p limit required allowed tree).1 =
      EdgeFactorRefutation.checkBranch A (demands A w) (massValue ∘ p) (massValue limit)
        required allowed tree := by
  induction tree generalizing required allowed with
  | expensive =>
    have cmp : (BinaryRational.le (priceCost p required).1 limit).1 = true ↔
        EdgeFactorRefutation.cost (massValue ∘ p) required ≤ massValue limit := by
      rw [BinaryRational.le_decode,FractionalCoverRawCore.code_le_iff]
      change massValue (priceCost p required).1 ≤ massValue limit ↔ _
      rw [priceCost_value]
    simp only [branch,EdgeFactorRefutation.checkBranch]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',← Bool.not_eq_true,cmp,decide_eq_true_eq]
    exact not_le
  | impossible =>
    have same : (packedChecks A (demands A w) (DirectDemandWire.mask allowed)).1 =
        RationalExactEdgeOracle.checkDemandCut A (demands A w) allowed := by
      apply Bool.eq_iff_iff.mpr
      rw [MeasuredDirectDemandClosure.packedChecks_value,MeasuredDirectDemandClosure.checks_value,
        RationalExactEdgeOracle.checkDemandCut_original_iff]
      exact ⟨fun hit => ⟨actual,hit⟩, And.right⟩
    simp only [branch,EdgeFactorRefutation.checkBranch,same]
  | split e included excluded left right =>
    have yes := left (insert e required) allowed actual
    have no := right required (allowed.erase e) ((Finset.erase_subset _ _).trans actual)
    by_cases fresh : e ∈ allowed ∧ e ∉ required
    · rw [branch,ite_eq_left fresh,EdgeFactorRefutation.checkBranch,decide_eq_true fresh,Bool.true_and,← yes,← no]
      cases seen : (branch A (demands A w) p limit (insert e required) allowed included).1 <;> simp [seen]
    · simp [branch,EdgeFactorRefutation.checkBranch,fresh]

private theorem demands_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (demandsPrepared (prepareRows A w).1).1 = demands A w :=
  (RationalClippedThresholdDistance.demandsPrepared_value (rows A w)).trans
    (RationalClippedThresholdDistance.thresholdDemands_eq A w)

/-- The supplied binary prices are nonnegative by construction. -/
def check {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (p : Edge n → Fraction)
    (tree : Proof n) : Bool × Nat :=
  let table := prepareRows A w
  let demand := demandsPrepared table.1
  let limit := priceBudget A w k p
  let evaluated := branch A demand.1 p limit.1 ∅ (arcSet A) tree
  (evaluated.1,table.2+demand.2+limit.2+evaluated.2+4)

theorem check_value {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (p : Edge n → Fraction) (tree : Proof n) :
    (check A w k p tree).1 = EdgeFactorRefutation.check A w k (massValue ∘ p) tree := by
  have nonnegative : ∀ e, 0 ≤ (massValue ∘ p) e := fun _ =>
    FractionalCoverRawCore.rational_nonneg _
  simp only [check,demands_value,EdgeFactorRefutation.check,decide_eq_true nonnegative,Bool.true_and]
  rw [branch_value A w p _ tree ∅ (arcSet A) (le_of_eq (arcSet_value _)),priceBudget_value]

theorem check_sound {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (p : Edge n → Fraction) (tree : Proof n) (accepted : (check A w k p tree).1 = true) :
    ¬ HasEdgeRoundingFactor (graph A) (weights w) (k : ℝ) :=
  EdgeFactorRefutation.check_sound A w k _ tree (check_value A w k p tree ▸ accepted)

private theorem stored_mono {q : Fraction} {a b : Nat} (fit : StoredBounded q a) (le : a ≤ b) :
    StoredBounded q b := ⟨fit.1.trans le,fit.2.trans le⟩

private theorem ordered_length_le {n : Nat} (C : Finset (Edge n)) :
    (ordered C).length ≤ n*n := by
  have cap := List.length_filter_le (fun e : Edge n => decide (e ∈ C)) (RetainedTapeInput.allPairs n)
  simpa only [ordered,show (RetainedTapeInput.allPairs n).length = n*n by simp [RetainedTapeInput.allPairs]] using cap

private theorem sumBound_mono (B : Nat) {m n : Nat} (fit : m ≤ n) :
    BinaryFractionalRows.sumBound m B ≤ BinaryFractionalRows.sumBound n B := by
  unfold BinaryFractionalRows.sumBound
  have width := Nat.add_le_add_right (Nat.mul_le_mul_right (B+1) (Nat.add_le_add_right fit 1)) 1
  exact Nat.add_le_add_right (Nat.mul_le_mul fit (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left width 2)) 4)) 1

private def subtotalWidth (n B : Nat) : Nat := n*n*(2*B+2)+1

private def comparisonWidth (n B : Nat) : Nat := B+subtotalWidth n B+1

private def priceBudgetFee (n B : Nat) : Nat :=
  n*n*(2048*(B+1)^2) + BinaryFractionalRows.sumBound (n*n) (2*B+1) +
    2048*(comparisonWidth n B+1)^2+4

private theorem priceBudget_paid {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (p : Edge n → Fraction) (B : Nat) (positive : 1 ≤ B) (factorFits : k.bits.length ≤ B)
    (weightFits : ∀ u v : Fin n, StoredBounded w[u.val][v.val] B)
    (priceFits : ∀ e, StoredBounded (p e) B) :
    StoredBounded (priceBudget A w k p).1 (comparisonWidth n B) ∧
      (priceBudget A w k p).2 ≤ priceBudgetFee n B := by
  let entries := products A w p
  let xs := entries.map Prod.fst
  have len : entries.length ≤ n*n := by
    simpa only [entries,products,List.length_map] using ordered_length_le (arcSet A)
  have xsLen : xs.length ≤ n*n := by simpa only [xs,List.length_map] using len
  have entriesFit (a : Fraction) (member : a ∈ xs) : StoredBounded a (2*B+1) := by
    obtain ⟨r,present,rfl⟩ := List.mem_map.mp member
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp present
    simpa only [Nat.two_mul] using BinaryRational.mul_stored_bounded
      (BinaryFractionalRows.stored_raw_bound (priceFits e))
      (BinaryFractionalRows.stored_raw_bound (weightFits e.1 e.2))
  have each (r : Fraction × Nat) (member : r ∈ entries) : r.2 ≤ 2048*(B+1)^2 := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    exact BinaryRational.mul_charge (priceFits e) (weightFits e.1 e.2)
  have paidProducts := RawWeightedMasses.total_le_length_mul entries (2048*(B+1)^2) each
  change (entries.map Prod.snd).sum ≤ entries.length*(2048*(B+1)^2) at paidProducts
  have paidSum := (BinaryFractionalRows.sum_charge xs (2*B+1) entriesFit).trans
    (sumBound_mono _ xsLen)
  have sumFit : StoredBounded (sum xs).1 (subtotalWidth n B) := by
    apply stored_mono (BinaryFractionalRows.sum_stored_bound xs (2*B+1)
      (fun a h => BinaryFractionalRows.stored_raw_bound (entriesFit a h)))
    unfold subtotalWidth
    rw [show 2*B+1+1 = 2*B+2 by omega]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ xsLen) 1
  have kFit : StoredBounded (natural k) B := ⟨factorFits,positive⟩
  have widthFit := BinaryRational.mul_stored_bounded (BinaryFractionalRows.stored_raw_bound kFit)
    (BinaryFractionalRows.stored_raw_bound sumFit)
  have paidMul := BinaryRational.mul_charge
    (stored_mono kFit (show B ≤ comparisonWidth n B by unfold comparisonWidth; omega))
    (stored_mono sumFit (show subtotalWidth n B ≤ comparisonWidth n B by unfold comparisonWidth; omega))
  refine ⟨widthFit,?_⟩
  change (entries.map Prod.snd).sum+(sum xs).2+(BinaryRational.mul (natural k) (sum xs).1).2+4 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (paidProducts.trans (Nat.mul_le_mul_right _ len)) paidSum) paidMul) 4

private def branchFee (n B : Nat) : Nat :=
  BinaryFractionalRows.sumBound (n*n) B + 2048*(comparisonWidth n B+1)^2 +
    packedChecksBudget n (n*n) + 4

def nodeCount {n : Nat} : Proof n → Nat
  | .expensive | .impossible => 1
  | .split _ included excluded => nodeCount included + nodeCount excluded + 1

theorem nodeCount_le_depth {n : Nat} (tree : Proof n) :
    nodeCount tree+1 ≤ 2^(tree.depth+1) := by
  induction tree with
  | expensive => rfl
  | impossible => rfl
  | split _ included excluded left right =>
    let h := max included.depth excluded.depth + 1
    have l := left.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right (le_max_left included.depth excluded.depth) 1))
    have r := right.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right (le_max_right included.depth excluded.depth) 1))
    change nodeCount included+nodeCount excluded+1+1 ≤ 2^(h+1)
    rw [pow_succ]
    change nodeCount included+1 ≤ 2^h at l
    change nodeCount excluded+1 ≤ 2^h at r
    omega

theorem check_nodes_le {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (p : Edge n → Fraction) (tree : Proof n) (accepted : (check A w k p tree).1 = true) :
    nodeCount tree+1 ≤ 2^((arcSet A).card+1) := by
  have depth := EdgeFactorRefutation.check_depth A w k (massValue ∘ p) tree
    (check_value A w k p tree ▸ accepted)
  exact (nodeCount_le_depth tree).trans
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right depth 1))

private theorem branch_paid {n : Nat} (A : Adjacency n) (D : List (Edge n)) (p : Edge n → Fraction)
    (limit : Fraction) (B : Nat) (tree : Proof n) (required allowed : Finset (Edge n))
    (demandFit : D.length ≤ n*n) (priceFits : ∀ e, StoredBounded (p e) B)
    (limitFit : StoredBounded limit (comparisonWidth n B)) :
    (branch A D p limit required allowed tree).2 ≤ nodeCount tree*branchFee n B := by
  induction tree generalizing required allowed with
  | expensive =>
    let xs := (ordered required).map p
    have len : xs.length ≤ n*n := by
      simpa only [xs,List.length_map] using ordered_length_le required
    have fields (q : Fraction) (member : q ∈ xs) : StoredBounded q B := by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
      exact priceFits e
    have cost := (BinaryFractionalRows.sum_charge xs B fields).trans (sumBound_mono _ len)
    have sumFit : StoredBounded (sum xs).1 (comparisonWidth n B) := by
      apply stored_mono (BinaryFractionalRows.sum_stored_bound xs B
        (fun q h => BinaryFractionalRows.stored_raw_bound (fields q h)))
      have below := Nat.mul_le_mul len (show B+1 ≤ 2*B+2 by omega)
      unfold comparisonWidth subtotalWidth
      omega
    have compared := BinaryRational.le_charge sumFit limitFit
    change (sum xs).2+(BinaryRational.le (sum xs).1 limit).2+4 ≤ 1*branchFee n B
    unfold branchFee
    omega
  | impossible =>
    have paid := (MeasuredDirectDemandClosure.packedChecks_paid A D (DirectDemandWire.mask allowed)).trans
      (MeasuredDirectDemandClosure.packedChecksBudget_mono le_rfl demandFit)
    unfold branch nodeCount branchFee
    dsimp only
    omega
  | split e included excluded yes no =>
    have yesBound := yes (insert e required) allowed
    have noBound := no required (allowed.erase e)
    have overhead : 4 ≤ branchFee n B := by unfold branchFee; omega
    rw [branch,nodeCount,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    split
    · dsimp only
      split <;> dsimp only <;> omega
    · dsimp only
      omega

def budget (n B nodes : Nat) : Nat :=
  (n*CachedDistanceTable.columnWork n B+n+1) +
    (n*n*(2048*(n*(B+2)+2)^2+7)+1) +
    priceBudgetFee n B + nodes*branchFee n B + 4

theorem check_paid {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (p : Edge n → Fraction)
    (tree : Proof n) (B : Nat) (positive : 1 ≤ B) (factorFits : k.bits.length ≤ B)
    (weightFits : ∀ u v : Fin n, StoredBounded w[u.val][v.val] B) (priceFits : ∀ e, StoredBounded (p e) B) :
    (check A w k p tree).2 ≤ budget n B (nodeCount tree) := by
  let D := (demandsPrepared (rows A w)).1
  have table := RationalClippedThresholdDistance.prepareRows_paid A w weightFits
  have pairs : (demandsPrepared (rows A w)).2 ≤ n*n*(2048*(n*(B+2)+2)^2+7)+1 := by
    simpa only [Nat.add_assoc] using RationalClippedThresholdDistance.demandsPrepared_paid (rows A w)
      (show 1 ≤ n*(B+2)+1 by omega) (RationalClippedThresholdDistance.preparedRows_width A w weightFits)
  have limit := priceBudget_paid A w k p B positive factorFits weightFits priceFits
  have branches := branch_paid A D p (priceBudget A w k p).1 B tree ∅ (arcSet A)
    (RationalClippedThresholdDistance.demandsPrepared_length_le (rows A w)) priceFits limit.1
  change (prepareRows A w).2+(demandsPrepared (rows A w)).2+(priceBudget A w k p).2+
    (branch A D p (priceBudget A w k p).1 ∅ (arcSet A) tree).2+4 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add table pairs) limit.2) branches) 4

/-- Check both sides of a claimed least factor. Zero needs only the upper witness. -/
def checkLeast {n s : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (cut : Fin s → Finset (Edge n)) (masses : Fin s → Fraction) (p : Edge n → Fraction)
    (tree : Proof n) : Bool × Nat :=
  let upper := MeasuredUpperCertificateGuard.check A w k cut masses
  if upper.1 then
    if k = 0 then (true,upper.2+4)
    else
      let below := check A w (k-1) p tree
      (below.1,upper.2+below.2+4)
  else (false,upper.2+4)

theorem checkLeast_value {n s : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (cut : Fin s → Finset (Edge n)) (masses : Fin s → Fraction) (p : Edge n → Fraction)
    (tree : Proof n) :
    (checkLeast A w k cut masses p tree).1 = EdgeFactorRefutation.checkLeast A w k cut
      (fun i => massValue (masses i)) (massValue ∘ p) tree := by
  unfold checkLeast EdgeFactorRefutation.checkLeast
  dsimp only
  rw [← MeasuredUpperCertificateGuard.check_value]
  split
  · rename_i accepted
    simp only [accepted,Bool.true_and]
    split
    · rfl
    · exact check_value A w (k-1) p tree
  · rename_i rejected
    rw [Bool.eq_false_of_not_eq_true rejected]
    rfl

theorem checkLeast_sound {n s : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (cut : Fin s → Finset (Edge n)) (masses : Fin s → Fraction) (p : Edge n → Fraction)
    (tree : Proof n) (accepted : (checkLeast A w k cut masses p tree).1 = true) :
    RationalInstanceEdgeFactor.least A w = k :=
  EdgeFactorRefutation.checkLeast_sound A w k cut _ _ tree (checkLeast_value A w k cut masses p tree ▸ accepted)

theorem checkLeast_paid {n s : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (cut : Fin s → Finset (Edge n)) (masses : Fin s → Fraction) (p : Edge n → Fraction)
    (tree : Proof n) (B : Nat) (positive : 1 ≤ B) (factorFits : k.bits.length ≤ B)
    (predecessorFits : (k-1).bits.length ≤ B)
    (weightFits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] B)
    (massFit : ∀ i, StoredBounded (masses i) B) (priceFits : ∀ e, StoredBounded (p e) B) :
    (checkLeast A w k cut masses p tree).2 ≤
      BinaryCertificateGuard.scalarBudget n s B + MeasuredUpperCertificateGuard.structuralBudget n s B +
        budget n B (nodeCount tree)+4 := by
  have upper := MeasuredUpperCertificateGuard.check_total_paid A w k cut masses B positive factorFits weightFits massFit
  have below := check_paid A w (k-1) p tree B positive predecessorFits (fun u v => weightFits (u,v)) priceFits
  unfold checkLeast
  dsimp only
  split
  · split <;> dsimp only <;> omega
  · omega

open BinaryFractionalWalkOracle (adjacent)
open MeasuredDirectDemandMask (table tableBudget labelEq comparisonCap)

private def prefixScan {α : Type*} (test : α → Bool × Nat) : List α → List α × Nat
  | [] => ([],1)
  | a::as =>
      let hit := test a
      let rest := prefixScan test as
      (if hit.1 then a::rest.1 else rest.1,hit.2+rest.2+3)

private theorem prefixScan_value {α : Type*} (test : α → Bool × Nat) (xs : List α) :
    (prefixScan test xs).1 = xs.filter (fun a => (test a).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [prefixScan,ih,List.filter_cons]

private theorem prefixScan_paid {α : Type*} (test : α → Bool × Nat) (xs : List α) (cap : Nat)
    (fits : ∀ x, (test x).2 ≤ cap) : (prefixScan test xs).2 ≤ xs.length*(cap+3)+1 := by
  induction xs with
  | nil => simp [prefixScan]
  | cons x xs later =>
    have head := fits x
    simp only [prefixScan,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def select {n : Nat} (mask : Adjacency n) : List (Edge n) × Nat :=
  prefixScan (fun e => adjacent mask e.1 e.2) (RetainedTapeInput.allPairs n)

private theorem select_value {n : Nat} (C : Finset (Edge n)) :
    (select (DirectDemandWire.mask C)).1 = ordered C := by
  rw [select,prefixScan_value,ordered]
  congr 1
  funext e
  simp [adjacent,DirectDemandWire.mask,EncodedArrayStorage.readCallback]

private theorem select_paid {n : Nat} (mask : Adjacency n) :
    (select mask).2 ≤ n*n*21+1 := by
  have paid := prefixScan_paid (fun e : Edge n => adjacent mask e.1 e.2)
    (RetainedTapeInput.allPairs n) 18 (fun _ => le_rfl)
  simpa [select,RetainedTapeInput.allPairs] using paid

private theorem actual_mask {n : Nat} (A : Adjacency n) :
    DirectDemandWire.mask (arcSet A) = A := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [DirectDemandWire.mask,Vector.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,arcSet_value,mem_graphEdges]
  rfl

private def edit {n : Nat} (mask : Adjacency n) (e : Edge n) (bit : Bool) : Adjacency n × Nat :=
  table fun s t =>
    let row := labelEq e.1 s
    let col := labelEq e.2 t
    if row.1 && col.1 then (bit,row.2+col.2+2)
    else
      let old := adjacent mask s t
      (old.1,row.2+col.2+old.2+2)

private theorem edit_cell {n : Nat} (mask : Adjacency n) (e : Edge n) (bit : Bool) (s t : Fin n) :
    (edit mask e bit).1[s.val][t.val] = if (s,t) = e then bit else mask[s.val][t.val] := by
  rw [edit,MeasuredDirectDemandMask.table_cell]
  by_cases same : (s,t) = e
  · cases same
    simp [MeasuredDirectDemandMask.labelEq_value]
  · have different : ¬ (e.1 = s ∧ e.2 = t) := fun both => same (Prod.ext both.1.symm both.2.symm)
    simp [MeasuredDirectDemandMask.labelEq_value,adjacent,EncodedArrayStorage.readCallback,same,different]

private theorem edit_add {n : Nat} (C : Finset (Edge n)) (e : Edge n) :
    (edit (DirectDemandWire.mask C) e true).1 = DirectDemandWire.mask (insert e C) := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  rw [edit_cell _ _ _ ⟨i,hi⟩ ⟨j,hj⟩]
  by_cases same : (⟨i,hi⟩,⟨j,hj⟩) = e <;> simp [DirectDemandWire.mask,same]

private theorem edit_erase {n : Nat} (C : Finset (Edge n)) (e : Edge n) :
    (edit (DirectDemandWire.mask C) e false).1 = DirectDemandWire.mask (C.erase e) := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  rw [edit_cell _ _ _ ⟨i,hi⟩ ⟨j,hj⟩]
  by_cases same : (⟨i,hi⟩,⟨j,hj⟩) = e <;> simp [DirectDemandWire.mask,same]

def maskEditBudget {R : Type*} [Semiring R] (n : R) : R := tableBudget n (2*comparisonCap n+20)

private theorem edit_paid {n : Nat} (mask : Adjacency n) (e : Edge n) (bit : Bool) :
    (edit mask e bit).2 ≤ maskEditBudget n := by
  apply MeasuredDirectDemandMask.table_paid
  intro s t
  have row := MeasuredDirectDemandMask.labelEq_paid e.1 s
  have col := MeasuredDirectDemandMask.labelEq_paid e.2 t
  dsimp only
  split <;> simp only [adjacent,EncodedArrayStorage.readCallback] <;> omega


private theorem adjacent_mask {n : Nat} (C : Finset (Edge n)) (e : Edge n) :
    (adjacent (DirectDemandWire.mask C) e.1 e.2).1 = decide (e ∈ C) := by
  simp [adjacent,DirectDemandWire.mask,EncodedArrayStorage.readCallback]

private def branchFlags {n : Nat} (A : Adjacency n) (D : List (Edge n)) (p : Edge n → Fraction)
    (limit : Fraction) : Adjacency n → Adjacency n → Proof n → Bool × Nat
  | required, _, .expensive =>
    let chosen := select required
    let total := sum (chosen.1.map p)
    let compare := BinaryRational.le total.1 limit
    (!compare.1,total.2+compare.2+4+chosen.2)
  | _, allowed, .impossible =>
    let cut := packedChecks A D allowed
    (!cut.1,cut.2+4)
  | required, allowed, .split arc included excluded =>
    let active := adjacent allowed arc.1 arc.2
    let already := adjacent required arc.1 arc.2
    let guard := active.2+already.2+4
    if active.1 && !already.1 then
      let insertWork := edit required arc true
      let yes := branchFlags A D p limit insertWork.1 allowed included
      if yes.1 then
        let eraseWork := edit allowed arc false
        let no := branchFlags A D p limit required eraseWork.1 excluded
        (no.1,yes.2+no.2+guard+insertWork.2+eraseWork.2)
      else (false,yes.2+guard+insertWork.2)
    else (false,guard)

def refutationBranchMaskBudget {R : Type*} [Semiring R] (n : R) : R := n*n*21+1+36+2*maskEditBudget n

private theorem branchFlags_refines {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (p : Edge n → Fraction) (limit : Fraction) (tree : Proof n) (required allowed : Finset (Edge n)) :
    (branchFlags A D p limit (DirectDemandWire.mask required) (DirectDemandWire.mask allowed) tree).1 =
      (branch A D p limit required allowed tree).1 ∧
    (branchFlags A D p limit (DirectDemandWire.mask required) (DirectDemandWire.mask allowed) tree).2 ≤
      (branch A D p limit required allowed tree).2 + nodeCount tree*refutationBranchMaskBudget n := by
  induction tree generalizing required allowed with
  | expensive =>
    have scan := select_paid (DirectDemandWire.mask required)
    constructor
    · simp [branchFlags,branch,select_value,priceCost]
    · simp only [branchFlags,branch,nodeCount,Nat.one_mul,select_value,priceCost]
      have cap : (select (DirectDemandWire.mask required)).2 ≤ refutationBranchMaskBudget n := by
        unfold refutationBranchMaskBudget
        omega
      exact Nat.add_le_add_left cap _
  | impossible =>
    simp [branchFlags,branch]
  | split e included excluded ihYes ihNo =>
    have yes := ihYes (insert e required) allowed
    have no := ihNo required (allowed.erase e)
    have insertion := edit_paid (DirectDemandWire.mask required) e true
    have erasure := edit_paid (DirectDemandWire.mask allowed) e false
    have adjoin := edit_add required e
    have remove := edit_erase allowed e
    have cap : 36+2*maskEditBudget n ≤ refutationBranchMaskBudget n := by
      unfold refutationBranchMaskBudget
      omega
    have guard : (decide (e ∈ allowed) && !decide (e ∈ required)) = true ↔
        e ∈ allowed ∧ e ∉ required := by simp
    have allowedRead : (adjacent (DirectDemandWire.mask allowed) e.1 e.2).2 = 18 := rfl
    have requiredRead : (adjacent (DirectDemandWire.mask required) e.1 e.2).2 = 18 := rfl
    simp only [branchFlags,branch,adjacent_mask,guard,allowedRead,requiredRead,Nat.add_mul,
      Nat.one_mul,nodeCount]
    by_cases enabled : e ∈ allowed ∧ e ∉ required
    · simp [enabled,adjoin,remove,yes.1]
      by_cases accepted : (branch A D p limit (insert e required) allowed included).1 = true
      · simp [accepted,no.1]
        omega
      · simp [accepted]
        omega
    · simp [enabled]
      omega


private def priceFlags {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (p : Edge n → Fraction) : Fraction × Nat :=
  let selected := select A
  let entries := selected.1.map fun e => BinaryRational.mul (p e) w[e.1.val][e.2.val]
  let total := sum (entries.map Prod.fst)
  let result := BinaryRational.mul (natural k) total.1
  (result.1,(entries.map Prod.snd).sum+total.2+result.2+4+selected.2)

private theorem priceFlags_eq {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (p : Edge n → Fraction) :
    priceFlags A w k p = ((priceBudget A w k p).1,(priceBudget A w k p).2+(select A).2) := by
  have selection : (select A).1 = ordered (arcSet A) :=
    (congrArg (fun mask => (select mask).1) (actual_mask A)).symm.trans (select_value (arcSet A))
  simp [priceFlags,priceBudget,selection,products]

/-- Start with the actual adjacency and update typed masks through the predecessor proof. -/
def checkFlags {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (p : Edge n → Fraction)
    (tree : Proof n) : Bool × Nat :=
  let input := prepareRows A w
  let demand := demandsPrepared input.1
  let limit := priceFlags A w k p
  let blank := table (n := n) (fun _ _ => (false,0))
  let reached := branchFlags A demand.1 p limit.1 blank.1 A tree
  (reached.1,input.2+demand.2+limit.2+reached.2+4+blank.2)

def refutationMaskBudget {R : Type*} [Semiring R] (n nodes : R) : R :=
  n*n*21+1 + tableBudget n 0+nodes*refutationBranchMaskBudget n

theorem checkFlags_refines {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (p : Edge n → Fraction)
    (tree : Proof n) :
    (checkFlags A w k p tree).1 = (check A w k p tree).1 ∧
    (checkFlags A w k p tree).2 ≤ (check A w k p tree).2 + refutationMaskBudget n (nodeCount tree) := by
  let blank := table (n := n) (fun _ _ => (false,0))
  let demandsList := (demandsPrepared (prepareRows A w).1).1
  have emptyMask : blank.1 = DirectDemandWire.mask (∅ : Finset (Edge n)) := by
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    rw [show blank.1[i][j] = false from MeasuredDirectDemandMask.table_cell _ ⟨i,hi⟩ ⟨j,hj⟩]
    simp [DirectDemandWire.mask]
  have blankFee : blank.2 ≤ tableBudget n 0 := MeasuredDirectDemandMask.table_paid _ (fun _ _ => le_rfl)
  have priced := select_paid A
  have reached := branchFlags_refines A demandsList p (priceBudget A w k p).1 tree ∅ (arcSet A)
  rw [actual_mask A,← emptyMask] at reached
  simp only [checkFlags,check,priceFlags_eq,refutationMaskBudget]
  constructor
  · exact reached.1
  · change (prepareRows A w).2+(demandsPrepared (prepareRows A w).1).2+
      ((priceBudget A w k p).2+(select A).2)+
      (branchFlags A demandsList p (priceBudget A w k p).1 blank.1 A tree).2+4+blank.2 ≤
      (prepareRows A w).2+(demandsPrepared (prepareRows A w).1).2+(priceBudget A w k p).2+
        (branch A demandsList p (priceBudget A w k p).1 ∅ (arcSet A) tree).2+4+
        (n*n*21+1 + tableBudget n 0+nodeCount tree*refutationBranchMaskBudget n)
    have paid := reached.2
    omega

theorem refutationMaskBudget_mono {n m nodes cap : Nat} (width : n ≤ m) (size : nodes ≤ cap) :
    refutationMaskBudget n nodes ≤ refutationMaskBudget m cap := by
  unfold refutationMaskBudget refutationBranchMaskBudget maskEditBudget tableBudget BinaryArrayBatch.childCeiling comparisonCap
  gcongr


private theorem select_length {n : Nat} (mask : Adjacency n) : (select mask).1.length ≤ n*n := by
  unfold select
  rw [prefixScan_value]
  exact (List.length_filter_le _ _).trans (by simp [RetainedTapeInput.allPairs])

private def collectPrices {n : Nat} (read : Edge n → Fraction × Nat) (edges : List (Edge n)) :
    List Fraction × Nat :=
  let items := edges.map read
  (items.map Prod.fst,(items.map Prod.snd).sum+3*edges.length+2)

private theorem collectPrices_value {n : Nat} (read : Edge n → Fraction × Nat) (value : Edge n → Fraction)
    (same : ∀ e, (read e).1 = value e) (edges : List (Edge n)) :
    (collectPrices read edges).1 = edges.map value := by
  simp [collectPrices,List.map_map,Function.comp_def,same]

private theorem collectPrices_paid {n : Nat} (read : Edge n → Fraction × Nat) (cap : Nat)
    (fits : ∀ e, (read e).2 ≤ cap) (edges : List (Edge n)) :
    (collectPrices read edges).2 ≤ edges.length*(cap+3)+2 := by
  have each : ∀ fee ∈ (edges.map read).map Prod.snd, fee ≤ cap := by
    intro fee member
    obtain ⟨entry,seen,rfl⟩ := List.mem_map.mp member
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp seen
    exact fits e
  have paid := List.sum_le_length_nsmul ((edges.map read).map Prod.snd) _ each
  simp only [List.length_map,nsmul_eq_mul] at paid
  unfold collectPrices
  rw [Nat.mul_add,Nat.mul_comm edges.length 3]
  exact Nat.add_le_add_right (Nat.add_le_add_right paid _) _

def priceReadBudget (n cap : Nat) : Nat := n*n*(cap+3)+2

private theorem collectSelected_paid {n : Nat} (read : Edge n → Fraction × Nat) (cap : Nat)
    (fits : ∀ e, (read e).2 ≤ cap) (mask : Adjacency n) :
    (collectPrices read (select mask).1).2 ≤ priceReadBudget n cap :=
  (collectPrices_paid read cap fits _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (select_length mask)) _)

private def branchPrices {n : Nat} (A : Adjacency n) (D : List (Edge n)) (read : Edge n → Fraction × Nat)
    (limit : Fraction) : Adjacency n → Adjacency n → Proof n → Bool × Nat
  | required, _, .expensive =>
    let chosen := select required
    let prices := collectPrices read chosen.1
    let total := sum prices.1
    let compare := BinaryRational.le total.1 limit
    (!compare.1,total.2+compare.2+4+chosen.2+prices.2)
  | _, allowed, .impossible =>
    let cut := packedChecks A D allowed
    (!cut.1,cut.2+4)
  | required, allowed, .split arc included excluded =>
    let active := adjacent allowed arc.1 arc.2
    let already := adjacent required arc.1 arc.2
    let guard := active.2+already.2+4
    if active.1 && !already.1 then
      let insertWork := edit required arc true
      let yes := branchPrices A D read limit insertWork.1 allowed included
      if yes.1 then
        let eraseWork := edit allowed arc false
        let no := branchPrices A D read limit required eraseWork.1 excluded
        (no.1,yes.2+no.2+guard+insertWork.2+eraseWork.2)
      else (false,yes.2+guard+insertWork.2)
    else (false,guard)

private theorem branchPrices_refines {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (read : Edge n → Fraction × Nat) (value : Edge n → Fraction) (cap : Nat)
    (same : ∀ e, (read e).1 = value e) (fits : ∀ e, (read e).2 ≤ cap)
    (limit : Fraction) (tree : Proof n) (required allowed : Adjacency n) :
    (branchPrices A D read limit required allowed tree).1 = (branchFlags A D value limit required allowed tree).1 ∧
    (branchPrices A D read limit required allowed tree).2 ≤
      (branchFlags A D value limit required allowed tree).2 + nodeCount tree*priceReadBudget n cap := by
  induction tree generalizing required allowed with
  | expensive =>
    have paid := collectSelected_paid read cap fits required
    constructor
    · simp only [branchPrices,branchFlags,collectPrices_value read value same]
    · simp only [branchPrices,branchFlags,collectPrices_value read value same,nodeCount,Nat.one_mul]
      exact Nat.add_le_add_left paid _
  | impossible =>
    simp [branchPrices,branchFlags]
  | split e included excluded ihYes ihNo =>
    have yes := ihYes (edit required e true).1 allowed
    have no := ihNo required (edit allowed e false).1
    simp only [branchPrices,branchFlags,nodeCount,Nat.add_mul,Nat.one_mul,yes.1]
    split
    · split
      · exact ⟨no.1,by have a := yes.2; have b := no.2; omega⟩
      · exact ⟨rfl,by have a := yes.2; omega⟩
    · exact ⟨rfl,by omega⟩


private def priceFlagsUsing {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (read : Edge n → Fraction × Nat) : Fraction × Nat :=
  let selected := select A
  let readbacks := selected.1.map fun e =>
    let q := read e
    (BinaryRational.mul q.1 w[e.1.val][e.2.val],q.2)
  let products := readbacks.map Prod.fst
  let total := sum (products.map Prod.fst)
  let result := BinaryRational.mul (natural k) total.1
  let readFee := (readbacks.map Prod.snd).sum+3*selected.1.length+2
  (result.1,(products.map Prod.snd).sum+total.2+result.2+4+selected.2+readFee)

private theorem priceFlagsUsing_refines {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (read : Edge n → Fraction × Nat) (value : Edge n → Fraction) (cap : Nat)
    (same : ∀ e, (read e).1 = value e) (fits : ∀ e, (read e).2 ≤ cap) :
    (priceFlagsUsing A w k read).1 = (priceFlags A w k value).1 ∧
    (priceFlagsUsing A w k read).2 ≤ (priceFlags A w k value).2+priceReadBudget n cap := by
  have fee := collectSelected_paid read cap fits A
  let edges := (select A).1
  have productsEq :
      (edges.map fun e => (BinaryRational.mul (read e).1 w[e.1.val][e.2.val],(read e).2)).map Prod.fst =
        edges.map fun e => BinaryRational.mul (value e) w[e.1.val][e.2.val] := by
    simp [List.map_map,Function.comp_def,same]
  have feesEq :
      (edges.map fun e => (BinaryRational.mul (read e).1 w[e.1.val][e.2.val],(read e).2)).map Prod.snd =
        (edges.map read).map Prod.snd := by
    simp [List.map_map,Function.comp_def]
  unfold priceFlagsUsing priceFlags
  dsimp only
  rw [show ((select A).1.map fun e =>
    (BinaryRational.mul (read e).1 w[e.1.val][e.2.val],(read e).2)).map Prod.fst =
      (select A).1.map fun e => BinaryRational.mul (value e) w[e.1.val][e.2.val] from productsEq]
  rw [show ((select A).1.map fun e =>
    (BinaryRational.mul (read e).1 w[e.1.val][e.2.val],(read e).2)).map Prod.snd =
      ((select A).1.map read).map Prod.snd from feesEq]
  exact ⟨rfl,Nat.add_le_add_left fee _⟩

/-- Refute the predecessor factor using charged accesses to its price table. -/
def checkPrices {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (read : Edge n → Fraction × Nat)
    (tree : Proof n) : Bool × Nat :=
  let input := prepareRows A w
  let demand := demandsPrepared input.1
  let limit := priceFlagsUsing A w k read
  let blank := table (n := n) (fun _ _ => (false,0))
  let reached := branchPrices A demand.1 read limit.1 blank.1 A tree
  (reached.1,input.2+demand.2+limit.2+reached.2+4+blank.2)

theorem checkPrices_refines {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (read : Edge n → Fraction × Nat) (value : Edge n → Fraction) (cap : Nat)
    (same : ∀ e, (read e).1 = value e) (fits : ∀ e, (read e).2 ≤ cap) (tree : Proof n) :
    (checkPrices A w k read tree).1 = (checkFlags A w k value tree).1 ∧
    (checkPrices A w k read tree).2 ≤
      (checkFlags A w k value tree).2+(nodeCount tree+1)*priceReadBudget n cap := by
  let blank := table (n := n) (fun _ _ => (false,0))
  let D := (demandsPrepared (prepareRows A w).1).1
  have limit := priceFlagsUsing_refines A w k read value cap same fits
  have reached := branchPrices_refines A D read value cap same fits (priceFlags A w k value).1
    tree blank.1 A
  simp only [checkPrices,checkFlags,limit.1,Nat.add_mul,Nat.one_mul]
  constructor
  · exact reached.1
  · have first := limit.2
    have later := reached.2
    dsimp only [D,blank] at later
    omega


open PhysicalCertificateMaskReads (CachedMask)

private def selectPhysical {n : Nat} (ready : Vector CachedMask 1) : List (Edge n) × Nat :=
  prefixScan (PhysicalRefutationMasks.read ready) (RetainedTapeInput.allPairs n)

private def selectPhysicalBudget (n : Nat) : Nat :=
  n*n*(PhysicalRefutationMasks.readBudget n+3)+1

private theorem selectPhysical_refines {n : Nat} (matrix : Adjacency n) (source : BinaryArithmetic.Bits) :
    (selectPhysical (n := n) (PhysicalRefutationMasks.prepare matrix source).1).1 = (select matrix).1 ∧
      (selectPhysical (n := n) (PhysicalRefutationMasks.prepare matrix source).1).2 ≤ selectPhysicalBudget n := by
  constructor
  · unfold selectPhysical select
    rw [prefixScan_value,prefixScan_value]
    have eq (e : Edge n) :
        (PhysicalRefutationMasks.read (PhysicalRefutationMasks.prepare matrix source).1 e).1 =
          (adjacent matrix e.1 e.2).1 := (PhysicalRefutationMasks.read_spec matrix source e).1
    simp only [eq]
  · have paid := prefixScan_paid (PhysicalRefutationMasks.read (PhysicalRefutationMasks.prepare matrix source).1)
      (RetainedTapeInput.allPairs n) (PhysicalRefutationMasks.readBudget n)
      (fun e => (PhysicalRefutationMasks.read_spec matrix source e).2)
    simpa [selectPhysical,selectPhysicalBudget,RetainedTapeInput.allPairs] using paid

private theorem editPhysical_value {n : Nat} (matrix : Adjacency n) (source : BinaryArithmetic.Bits)
    (e : Edge n) (bit : Bool) :
    (PhysicalRefutationMasks.edit (PhysicalRefutationMasks.prepare matrix source).1 e bit).1 =
      (edit matrix e bit).1 := by
  apply Vector.ext
  intro u hu
  apply Vector.ext
  intro v hv
  exact (PhysicalRefutationMasks.edit_at matrix source e bit ⟨u,hu⟩ ⟨v,hv⟩).trans
    (edit_cell matrix e bit ⟨u,hu⟩ ⟨v,hv⟩).symm

private def branchPhysicalMasksWithClosure {n : Nat} (read : Edge n → Fraction × Nat)
    (limit : Fraction) (source : BinaryArithmetic.Bits) (checkClosed : Vector CachedMask 1 → Bool × Nat) :
    Vector CachedMask 1 → Vector CachedMask 1 → Proof n → Bool × Nat
  | required, _, .expensive =>
    let chosen := selectPhysical (n := n) required
    let prices := collectPrices read chosen.1
    let total := sum prices.1
    let compare := BinaryRational.le total.1 limit
    (!compare.1,total.2+compare.2+4+chosen.2+prices.2)
  | _, allowed, .impossible =>
    let cut := checkClosed allowed
    (!cut.1,cut.2+4)
  | required, allowed, .split arc included excluded =>
    let active := PhysicalRefutationMasks.read allowed arc
    let already := PhysicalRefutationMasks.read required arc
    let guard := active.2+already.2+4
    if active.1 && !already.1 then
      let insertWork := PhysicalRefutationMasks.edit required arc true
      let inserted := PhysicalRefutationMasks.prepare insertWork.1 source
      let yes := branchPhysicalMasksWithClosure read limit source checkClosed inserted.1 allowed included
      if yes.1 then
        let eraseWork := PhysicalRefutationMasks.edit allowed arc false
        let removed := PhysicalRefutationMasks.prepare eraseWork.1 source
        let no := branchPhysicalMasksWithClosure read limit source checkClosed required removed.1 excluded
        (no.1,yes.2+no.2+guard+insertWork.2+eraseWork.2+inserted.2+removed.2)
      else (false,yes.2+guard+insertWork.2+inserted.2)
    else (false,guard)

private def checkedPhysicalClosure {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (allowed : Vector CachedMask 1) : Bool × Nat :=
  let matrix := PhysicalRefutationMasks.reshape allowed
  let cut := packedChecks A D matrix.1
  (cut.1,matrix.2+cut.2)

private def branchPhysicalMasks {n : Nat} (A : Adjacency n) (D : List (Edge n)) (read : Edge n → Fraction × Nat)
    (limit : Fraction) (source : BinaryArithmetic.Bits)
    (required allowed : Vector CachedMask 1) (tree : Proof n) : Bool × Nat :=
  branchPhysicalMasksWithClosure read limit source (checkedPhysicalClosure A D) required allowed tree

def physicalNodeBudget (n : Nat) : Nat :=
  selectPhysicalBudget n + tableBudget n (PhysicalRefutationMasks.readBudget n) +
    2*PhysicalRefutationMasks.readBudget n+
    2*(PhysicalRefutationMasks.editBudget n+PhysicalRefutationMasks.prepBudget n)

private theorem branchPhysicalMasks_refines {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (read : Edge n → Fraction × Nat) (limit : Fraction) (source : BinaryArithmetic.Bits)
    (tree : Proof n) (required allowed : Adjacency n) :
    (branchPhysicalMasks A D read limit source (PhysicalRefutationMasks.prepare required source).1
      (PhysicalRefutationMasks.prepare allowed source).1 tree).1 =
      (branchPrices A D read limit required allowed tree).1 ∧
    (branchPhysicalMasks A D read limit source (PhysicalRefutationMasks.prepare required source).1
      (PhysicalRefutationMasks.prepare allowed source).1 tree).2 ≤
      (branchPrices A D read limit required allowed tree).2 + nodeCount tree*physicalNodeBudget n := by
  induction tree generalizing required allowed with
  | expensive =>
    obtain ⟨same,paid⟩ := selectPhysical_refines required source
    simp only [branchPhysicalMasks,branchPhysicalMasksWithClosure,branchPrices,same,nodeCount,Nat.one_mul]
    constructor
    · exact True.intro
    · unfold physicalNodeBudget
      omega
  | impossible =>
    obtain ⟨same,paid⟩ := PhysicalRefutationMasks.reshape_spec allowed source
    simp only [branchPhysicalMasks,branchPhysicalMasksWithClosure,checkedPhysicalClosure,branchPrices,same,nodeCount,Nat.one_mul]
    constructor
    · exact True.intro
    · unfold physicalNodeBudget
      omega
  | split e included excluded ihYes ihNo =>
    have yes := ihYes (edit required e true).1 allowed
    have no := ihNo required (edit allowed e false).1
    simp only [branchPhysicalMasks] at yes no
    have a := PhysicalRefutationMasks.read_spec allowed source e
    have r := PhysicalRefutationMasks.read_spec required source e
    have active : (PhysicalRefutationMasks.read (PhysicalRefutationMasks.prepare allowed source).1 e).1 =
        (adjacent allowed e.1 e.2).1 := a.1
    have already : (PhysicalRefutationMasks.read (PhysicalRefutationMasks.prepare required source).1 e).1 =
        (adjacent required e.1 e.2).1 := r.1
    have setReq := editPhysical_value required source e true
    have setAllow := editPhysical_value allowed source e false
    have editReq := PhysicalRefutationMasks.edit_paid required source e true
    have editAllow := PhysicalRefutationMasks.edit_paid allowed source e false
    have prepReq := PhysicalRefutationMasks.prepare_paid (edit required e true).1 source
    have prepAllow := PhysicalRefutationMasks.prepare_paid (edit allowed e false).1 source
    have addReq := yes.2
    have addAllow := no.2
    have aFee := a.2
    have rFee := r.2
    simp only [branchPhysicalMasks,branchPhysicalMasksWithClosure,branchPrices,active,already,setReq,setAllow,yes.1,nodeCount,
      Nat.add_mul,Nat.one_mul]
    have feeFloor : 2*PhysicalRefutationMasks.readBudget n+
        2*(PhysicalRefutationMasks.editBudget n+PhysicalRefutationMasks.prepBudget n) ≤
        physicalNodeBudget n := by unfold physicalNodeBudget; omega
    split
    · split
      · exact ⟨no.1,by omega⟩
      · exact ⟨rfl,by omega⟩
    · exact ⟨rfl,by omega⟩

private def checkedClosureFromCaches {n : Nat} (D : List (Edge n))
    (original allowed : Vector CachedMask 1) : Bool × Nat :=
  MeasuredDirectDemandClosure.packedChecksFromFlags D
    (PhysicalRefutationMasks.read original) (PhysicalRefutationMasks.read allowed)

def predecessorClosureCost {R : Type*} [Semiring R] (n : R) : R :=
  MeasuredDirectDemandClosure.residualReadBudget n
    (PhysicalRefutationMasks.readCost n) (PhysicalRefutationMasks.readCost n)

private theorem checkedClosureFromCaches_refines {n : Nat} (A allowed : Adjacency n)
    (D : List (Edge n)) (source : BinaryArithmetic.Bits) :
    let original := (PhysicalRefutationMasks.prepare A source).1
    let permit := (PhysicalRefutationMasks.prepare allowed source).1
    (checkedClosureFromCaches D original permit).1 = (checkedPhysicalClosure A D permit).1 ∧
    (checkedClosureFromCaches D original permit).2 ≤
      (checkedPhysicalClosure A D permit).2+predecessorClosureCost n := by
  let original := (PhysicalRefutationMasks.prepare A source).1
  let permit := (PhysicalRefutationMasks.prepare allowed source).1
  let before := PhysicalRefutationMasks.read (n := n) original
  let excluded := PhysicalRefutationMasks.read (n := n) permit
  let matrix := PhysicalRefutationMasks.reshape (n := n) permit
  have graphValue (e : Edge n) : (before e).1 = A[e.1.val][e.2.val] :=
    (PhysicalRefutationMasks.read_spec A source e).1
  have cutValue (e : Edge n) : (excluded e).1 = matrix.1[e.1.val][e.2.val] :=
    (MeasuredDirectDemandMask.table_cell (fun s t => excluded (s,t)) e.1 e.2).symm
  have graphPaid (e : Edge n) : (before e).2 ≤ PhysicalRefutationMasks.readBudget n :=
    (PhysicalRefutationMasks.read_spec A source e).2
  have cutPaid (e : Edge n) : (excluded e).2 ≤ PhysicalRefutationMasks.readBudget n :=
    (PhysicalRefutationMasks.read_spec allowed source e).2
  obtain ⟨same,paid⟩ := MeasuredDirectDemandClosure.packedChecksFromFlags_refines
    A matrix.1 D before excluded graphValue cutValue graphPaid cutPaid
  constructor
  · exact same
  · unfold predecessorClosureCost
    rw [PhysicalRefutationMasks.readCost_nat]
    exact paid.trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)

set_option maxHeartbeats 800000 in
private theorem branchPhysicalClosure_refines {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (read : Edge n → Fraction × Nat) (limit : Fraction) (source : BinaryArithmetic.Bits)
    (tree : Proof n) (required allowed : Adjacency n) :
    let requiredCache := (PhysicalRefutationMasks.prepare required source).1
    let allowedCache := (PhysicalRefutationMasks.prepare allowed source).1
    let direct := branchPhysicalMasksWithClosure read limit source
      (checkedClosureFromCaches D (PhysicalRefutationMasks.prepare A source).1)
      requiredCache allowedCache tree
    let previous := branchPhysicalMasks A D read limit source requiredCache allowedCache tree
    direct.1 = previous.1 ∧ direct.2 ≤ previous.2+nodeCount tree*predecessorClosureCost n := by
  induction tree generalizing required allowed with
  | expensive =>
    simp only [branchPhysicalMasks,branchPhysicalMasksWithClosure,nodeCount,Nat.one_mul]
    exact ⟨True.intro,Nat.le_add_right _ _⟩
  | impossible =>
    obtain ⟨same,fee⟩ := checkedClosureFromCaches_refines A allowed D source
    simp only [branchPhysicalMasks,branchPhysicalMasksWithClosure,nodeCount,Nat.one_mul,same]
    exact ⟨True.intro,by omega⟩
  | split e included excluded ihYes ihNo =>
    have yes := ihYes (edit required e true).1 allowed
    have no := ihNo required (edit allowed e false).1
    simp only [branchPhysicalMasks] at yes no
    have setReq := editPhysical_value required source e true
    have setAllow := editPhysical_value allowed source e false
    have addReq := yes.2
    have addAllow := no.2
    simp only [branchPhysicalMasks,branchPhysicalMasksWithClosure,setReq,setAllow,yes.1,nodeCount,
      Nat.add_mul,Nat.one_mul]
    split
    · split
      · exact ⟨no.1,by omega⟩
      · exact ⟨rfl,by omega⟩
    · exact ⟨rfl,by omega⟩

private def checkPhysicalMasksFromAllowedAndClosure {n : Nat}
    (read : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits)
    (limit : Fraction × Nat) (allowed : Vector CachedMask 1)
    (checkClosed : Vector CachedMask 1 → Bool × Nat) : Bool × Nat :=
  let blank := table (n := n) (fun _ _ => (false,0))
  let required := PhysicalRefutationMasks.prepare blank.1 source
  let reached := branchPhysicalMasksWithClosure read limit.1 source checkClosed required.1 allowed tree
  (reached.1,limit.2+reached.2+4+blank.2+required.2)

private def checkPhysicalMasksFromAllowed {n : Nat} (A : Adjacency n) (demands : List (Edge n))
    (read : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits)
    (limit : Fraction × Nat) (allowed : Vector CachedMask 1) : Bool × Nat :=
  checkPhysicalMasksFromAllowedAndClosure read tree source limit allowed (checkedPhysicalClosure A demands)

private def checkPhysicalMasksUsingDemands {n : Nat} (A : Adjacency n) (demands : List (Edge n))
    (read : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits)
    (limit : Fraction × Nat) : Bool × Nat :=
  let allowed := PhysicalRefutationMasks.prepare A source
  let result := checkPhysicalMasksFromAllowed A demands read tree source limit allowed.1
  (result.1,result.2+allowed.2)

private def checkPhysicalMasksUsingLimit {n : Nat} (A : Adjacency n) (w : Weights n)
    (read : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits)
    (limit : Fraction × Nat) : Bool × Nat :=
  let input := prepareRows A w
  let demand := demandsPrepared input.1
  let result := checkPhysicalMasksUsingDemands A demand.1 read tree source limit
  (result.1,result.2+input.2+demand.2)

/-- Run the lower check with address-backed mask reads and updates. -/
def checkPhysicalMasks {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (read : Edge n → Fraction × Nat)
    (tree : Proof n) (source : BinaryArithmetic.Bits) : Bool × Nat :=
  checkPhysicalMasksUsingLimit A w read tree source (priceFlagsUsing A w k read)

private def priceFlagsForSelection {n : Nat} (selected : List (Edge n) × Nat) (k : Nat)
    (price weight : Edge n → Fraction × Nat) : Fraction × Nat :=
  let terms := selected.1.map fun e =>
    let p := price e
    let w := weight e
    (BinaryRational.mul p.1 w.1, p.2+w.2)
  let products := terms.map Prod.fst
  let total := sum (products.map Prod.fst)
  let result := BinaryRational.mul (natural k) total.1
  let readFee := (terms.map Prod.snd).sum+3*selected.1.length+2
  (result.1,(products.map Prod.snd).sum+total.2+result.2+4+selected.2+readFee)

private def priceFlagsUsingWeight {n : Nat} (A : Adjacency n) (k : Nat)
    (price weight : Edge n → Fraction × Nat) : Fraction × Nat :=
  priceFlagsForSelection (select A) k price weight

private theorem priceFlagsUsingWeight_refines {n cap : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (price weight : Edge n → Fraction × Nat)
    (same : ∀ e, (weight e).1 = w[e.1.val][e.2.val]) (paid : ∀ e, (weight e).2 ≤ cap) :
    (priceFlagsUsingWeight A k price weight).1 = (priceFlagsUsing A w k price).1 ∧
    (priceFlagsUsingWeight A k price weight).2 ≤ (priceFlagsUsing A w k price).2 + n*n*cap := by
  let edges := (select A).1
  have fees (xs : List (Edge n)) :
      (xs.map fun e => (price e).2+(weight e).2).sum ≤
        (xs.map fun e => (price e).2).sum + xs.length*cap := by
    induction xs with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      have one := paid e
      omega
  have size := Nat.mul_le_mul_right cap (select_length A)
  have totalFee := fees edges
  dsimp only [edges] at totalFee
  simp only [priceFlagsUsingWeight,priceFlagsForSelection,priceFlagsUsing,List.map_map,Function.comp_def,same]
  exact ⟨True.intro,by omega⟩

/-- Read original graph weights for the actual weighted predecessor-price limit. -/
def checkPhysicalWeights {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (price weight : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits) :
    Bool × Nat :=
  checkPhysicalMasksUsingLimit A w price tree source (priceFlagsUsingWeight A k price weight)

/-- Reuse a shared demand computation. Only predecessor checking is charged here. -/
def checkPhysicalWeightsOn {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat)
    (price weight : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits) :
    Bool × Nat :=
  checkPhysicalMasksUsingDemands A demands price tree source (priceFlagsUsingWeight A k price weight)

/-- Reuse the original cached adjacency for selecting the price terms and as
the predecessor tree's initial allowed mask. -/
def checkPhysicalWeightsFrom {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat)
    (price weight : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits)
    (cached : Vector CachedMask 1) : Bool × Nat :=
  let limit := priceFlagsForSelection (selectPhysical (n := n) cached) k price weight
  checkPhysicalMasksFromAllowed A demands price tree source limit cached

/-- The original and allowed masks supply read callbacks to reached
impossibility leaves. No intermediate allowed-mask reshape is needed. -/
def checkPhysicalWeightsWithCachedClosureFrom {n : Nat} (demands : List (Edge n)) (k : Nat)
    (price weight : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits)
    (cached : Vector CachedMask 1) : Bool × Nat :=
  let limit := priceFlagsForSelection (selectPhysical (n := n) cached) k price weight
  checkPhysicalMasksFromAllowedAndClosure price tree source limit cached (checkedClosureFromCaches demands cached)

theorem checkPhysicalWeightsWithCachedClosureFrom_refines {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat)
    (price weight : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits) :
    let cached := (PhysicalRefutationMasks.prepare A source).1
    (checkPhysicalWeightsWithCachedClosureFrom demands k price weight tree source cached).1 =
      (checkPhysicalWeightsFrom A demands k price weight tree source cached).1 ∧
    (checkPhysicalWeightsWithCachedClosureFrom demands k price weight tree source cached).2 ≤
      (checkPhysicalWeightsFrom A demands k price weight tree source cached).2 +
        nodeCount tree*predecessorClosureCost n := by
  let cached := (PhysicalRefutationMasks.prepare A source).1
  let limit := priceFlagsForSelection (selectPhysical (n := n) cached) k price weight
  let blank := table (n := n) (fun _ _ => (false,0))
  have branch := branchPhysicalClosure_refines A demands price limit.1 source tree blank.1 A
  constructor
  · exact branch.1
  · unfold checkPhysicalWeightsWithCachedClosureFrom checkPhysicalWeightsFrom
      checkPhysicalMasksFromAllowed checkPhysicalMasksFromAllowedAndClosure
    dsimp only
    have fee := branch.2
    dsimp only [blank,limit,cached,branchPhysicalMasks] at fee
    omega

def sharedAllowedCost {R : Type*} [Semiring R] (n : R) : R :=
  let cap := PhysicalRefutationMasks.readCost n
  n*n*(cap+3)+1

theorem sharedAllowedCost_nat (n : Nat) : sharedAllowedCost n = selectPhysicalBudget n := rfl

private theorem priceFlagsForSelection_refines {n extra : Nat} (new old : List (Edge n) × Nat) (k : Nat)
    (price weight : Edge n → Fraction × Nat) (same : new.1 = old.1) (paid : new.2 ≤ old.2+extra) :
    (priceFlagsForSelection new k price weight).1 = (priceFlagsForSelection old k price weight).1 ∧
    (priceFlagsForSelection new k price weight).2 ≤ (priceFlagsForSelection old k price weight).2+extra := by
  simp only [priceFlagsForSelection,same]
  exact ⟨True.intro,by omega⟩

theorem checkPhysicalWeightsFrom_refines {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat)
    (price weight : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits) :
    let cached := (PhysicalRefutationMasks.prepare A source).1
    (checkPhysicalWeightsFrom A demands k price weight tree source cached).1 =
      (checkPhysicalWeightsOn A demands k price weight tree source).1 ∧
    (checkPhysicalWeightsFrom A demands k price weight tree source cached).2 ≤
      (checkPhysicalWeightsOn A demands k price weight tree source).2+sharedAllowedCost n := by
  let cached := (PhysicalRefutationMasks.prepare A source).1
  have selected := selectPhysical_refines A source
  have cap : (selectPhysical (n := n) cached).2 ≤ (select A).2+sharedAllowedCost n := by
    rw [sharedAllowedCost_nat]
    exact selected.2.trans (Nat.le_add_left _ _)
  have limit := priceFlagsForSelection_refines (selectPhysical (n := n) cached) (select A) k price weight
    selected.1 cap
  unfold checkPhysicalWeightsFrom checkPhysicalWeightsOn checkPhysicalMasksUsingDemands
    checkPhysicalMasksFromAllowed checkPhysicalMasksFromAllowedAndClosure priceFlagsUsingWeight
  dsimp only
  have same := limit.1
  have paid := limit.2
  dsimp only [cached] at same paid
  rw [same]
  exact ⟨rfl,by omega⟩

theorem checkPhysicalWeights_eq {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (price weight : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits) :
    let table := prepareRows A w
    let demands := demandsPrepared table.1
    let checked := checkPhysicalWeightsOn A demands.1 k price weight tree source
    checkPhysicalWeights A w k price weight tree source =
      (checked.1,checked.2+table.2+demands.2) := rfl

theorem checkPhysicalWeights_refines {n cap : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (price weight : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits)
    (same : ∀ e, (weight e).1 = w[e.1.val][e.2.val]) (paid : ∀ e, (weight e).2 ≤ cap) :
    (checkPhysicalWeights A w k price weight tree source).1 =
      (checkPhysicalMasks A w k price tree source).1 ∧
    (checkPhysicalWeights A w k price weight tree source).2 ≤
      (checkPhysicalMasks A w k price tree source).2 + n*n*cap := by
  obtain ⟨value, bound⟩ := priceFlagsUsingWeight_refines A w k price weight same paid
  unfold checkPhysicalWeights checkPhysicalMasks checkPhysicalMasksUsingLimit checkPhysicalMasksUsingDemands checkPhysicalMasksFromAllowed checkPhysicalMasksFromAllowedAndClosure
  dsimp only
  rw [value]
  exact ⟨rfl,by omega⟩

def physicalMaskBudget (n count : Nat) : Nat :=
  2*PhysicalRefutationMasks.prepBudget n+count*physicalNodeBudget n

theorem checkPhysicalMasks_refines {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (read : Edge n → Fraction × Nat) (tree : Proof n) (source : BinaryArithmetic.Bits) :
    (checkPhysicalMasks A w k read tree source).1 = (checkPrices A w k read tree).1 ∧
    (checkPhysicalMasks A w k read tree source).2 ≤
      (checkPrices A w k read tree).2+physicalMaskBudget n (nodeCount tree) := by
  let blank := table (n := n) (fun _ _ => (false,0))
  let D := (demandsPrepared (prepareRows A w).1).1
  let limit := priceFlagsUsing A w k read
  obtain ⟨same,branchPaid⟩ := branchPhysicalMasks_refines A D read limit.1 source tree blank.1 A
  have initReq := PhysicalRefutationMasks.prepare_paid blank.1 source
  have initAllow := PhysicalRefutationMasks.prepare_paid A source
  constructor
  · exact same
  · unfold checkPhysicalMasks checkPhysicalMasksUsingLimit checkPhysicalMasksUsingDemands checkPhysicalMasksFromAllowed checkPhysicalMasksFromAllowedAndClosure checkPrices physicalMaskBudget
    dsimp only [D,limit,blank] at branchPaid initReq ⊢
    dsimp only [branchPhysicalMasks] at branchPaid
    omega


def physicalMaskCost {R : Type*} [Semiring R] (n count : R) : R :=
  let read := PhysicalRefutationMasks.readCost n
  let prep := PhysicalRefutationMasks.prepCost n
  let scan := n*n*(read+3)+1
  let edit := tableBudget n (2*comparisonCap n+read+2)
  let node := scan+tableBudget n read+2*read+2*(edit+prep)
  2*prep+count*node

theorem physicalMaskCost_nat (n count : Nat) :
    physicalMaskCost n count = physicalMaskBudget n count := rfl

theorem physicalMaskCost_eval (n nodes : Polynomial Nat) (span : Nat) :
    (physicalMaskCost n nodes).eval span = physicalMaskCost (n.eval span) (nodes.eval span) := by
  simp [physicalMaskCost, PhysicalRefutationMasks.prepCost_eval, PhysicalRefutationMasks.readCost_eval,
    MeasuredDirectDemandMask.tableBudget, MeasuredDirectDemandMask.comparisonCap, BinaryArrayBatch.childCeiling]

theorem physicalMaskCost_mono {n cap nodes limit : Nat} (fits : n ≤ cap) (size : nodes ≤ limit) :
    physicalMaskCost n nodes ≤ physicalMaskCost cap limit := by
  have read := PhysicalRefutationMasks.readCost_mono fits
  have prep := PhysicalRefutationMasks.prepCost_mono fits
  unfold physicalMaskCost MeasuredDirectDemandMask.tableBudget MeasuredDirectDemandMask.comparisonCap
    BinaryArrayBatch.childCeiling
  dsimp only
  gcongr

end DirectedFlowCutGap.MeasuredFactorRefutation
