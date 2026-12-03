import DirectedFlowCutGap.MeasuredPathMembership
import DirectedFlowCutGap.MeasuredCommonArcs
import DirectedFlowCutGap.NormalizedSurplusQuota

/-! Lift only the selected residual cut, using paid binary arc comparisons
and a scan of the original mask. -/
namespace DirectedFlowCutGap.MeasuredResidualLift

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredCommonArcs (maskSupport mem_maskSupport)
open MeasuredPathMembership (arc arc_value arc_charge arcComparisonWork)

theorem quota_card {n : Nat} (A : Adjacency n) (w : Weights n)
    {cut : Finset (Edge n)} (member : cut ∈ NormalizedSurplusQuota.cuts A w) :
    cut.card ≤ 1 := by
  unfold NormalizedSurplusQuota.cuts at member
  dsimp only at member
  split at member
  · unfold RationalUnitBudgetEdgeFamily.quotaCuts at member
    obtain ⟨e, _, selected⟩ := List.mem_flatMap.mp member
    obtain ⟨_, equal⟩ := List.mem_replicate.mp selected
    simp [equal]
  · have equal : cut = ∅ := List.mem_singleton.mp member
    simp [equal]

private def combine (left right : Bool × Nat) : Bool × Nat :=
  (left.1 || right.1, left.2 + right.2 + 4)

private instance : Std.Commutative combine where
  comm left right := by simp only [combine, Bool.or_comm, Nat.add_comm]

private instance : Std.Associative combine where
  assoc left mid right := by
    apply Prod.ext
    · simp only [combine, Bool.or_assoc]
    · change left.2 + mid.2 + 4 + right.2 + 4 = left.2 + (mid.2 + right.2 + 4) + 4
      omega

private def search {n : Nat} (cut : Finset (Edge n)) (e : Edge n) : Bool × Nat :=
  cut.fold combine (false,1) (MeasuredPathMembership.sameArc e)

private theorem search_value {n : Nat} (cut : Finset (Edge n)) (e : Edge n) :
    (search cut e).1 = true ↔ e ∈ cut := by
  induction cut using Finset.induction_on with
  | empty => simp [search]
  | insert a rest fresh ih =>
    rw [search, Finset.fold_insert fresh]
    change ((MeasuredPathMembership.sameArc e a).1 || (search rest e).1) = true ↔ e ∈ insert a rest
    simp only [Bool.or_eq_true, MeasuredPathMembership.sameArc_value, ih, Finset.mem_insert]

private theorem search_paid {n : Nat} (cut : Finset (Edge n)) (e : Edge n) :
    (search cut e).2 ≤ cut.card * (arcComparisonWork n.size + 4) + 1 := by
  induction cut using Finset.induction_on with
  | empty => simp [search]
  | insert a rest fresh ih =>
    have compared := MeasuredPathMembership.sameArc_charge e a
    rw [search, Finset.fold_insert fresh, Finset.card_insert_of_notMem fresh, Nat.add_mul, Nat.one_mul]
    change (MeasuredPathMembership.sameArc e a).2 + (search rest e).2 + 4 ≤ _
    omega

private def cell {n : Nat} (paid : Adjacency n) (residual : Finset (Edge n)) (e : Edge n) :
    Bool × Nat :=
  if paid[e.1.val][e.2.val] then (true, 4) else
    let observed := search residual e
    (observed.1, observed.2 + 5)

private theorem cell_value {n : Nat} (paid : Adjacency n) (cut : Finset (Edge n)) (e : Edge n) :
    (cell paid cut e).1 = true ↔ e ∈ cut ∪ maskSupport paid := by
  by_cases already : paid[e.1.val][e.2.val] = true
  · simp [cell, already]
  · simp [cell, already, search_value]

private def cellBudget (n cap : Nat) : Nat := cap * (arcComparisonWork n + 4) + 6

private theorem cell_paid {n cap : Nat} (paid : Adjacency n) (residual : Finset (Edge n)) (e : Edge n)
    (small : residual.card ≤ cap) :
    (cell paid residual e).2 ≤ cellBudget n cap := by
  have size : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have monotone : arcComparisonWork n.size ≤ arcComparisonWork n := by
    unfold arcComparisonWork MeasuredPathMembership.vertexComparisonWork
    gcongr
  have upper : residual.card * (arcComparisonWork n.size + 4) ≤ cap * (arcComparisonWork n + 4) := by
    gcongr
  have measured := search_paid residual e
  unfold cell cellBudget
  split
  · omega
  · change (search residual e).2 + 5 ≤ _
    omega

private def layoutWork (n : Nat) : Nat := 36 * n * n + 16 * n + 16

def lift {n : Nat} (paid : Adjacency n) (cut : Finset (Edge n)) : Finset (Edge n) × Nat :=
  let cells : Vector (Vector (Bool × Nat) n) n :=
    Vector.ofFn fun u => Vector.ofFn fun v => cell paid cut (u,v)
  let mask : Adjacency n := Vector.ofFn fun u => Vector.ofFn fun v => cells[u.val][v.val].1
  let fees := (RetainedTapeInput.allPairs n).map fun e => cells[e.1.val][e.2.val].2
  (maskSupport mask, fees.sum + layoutWork n)

def budgetAt (n cap : Nat) : Nat := n * n * cellBudget n cap + layoutWork n

def budget (n : Nat) : Nat := budgetAt n 1

theorem lift_value {n : Nat} (paid : Adjacency n) (cut : Finset (Edge n)) :
    (lift paid cut).1 = cut ∪ maskSupport paid := by
  ext e
  rw [show (lift paid cut).1 = maskSupport _ from rfl, mem_maskSupport]
  simpa only [Vector.getElem_ofFn, Fin.eta] using cell_value paid cut e

theorem lift_paid_at {n cap : Nat} (paid : Adjacency n) (cut : Finset (Edge n)) (small : cut.card ≤ cap) :
    (lift paid cut).2 ≤ budgetAt n cap := by
  let fees := (RetainedTapeInput.allPairs n).map fun e => (cell paid cut (e.1, e.2)).2
  have each (fee : Nat) (member : fee ∈ fees) : fee ≤ cellBudget n cap := by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp member
    apply cell_paid
    simpa using small
  have amount : fees.length = n * n := by simp [fees, RetainedTapeInput.allPairs]
  have paidFees := List.sum_le_length_nsmul fees _ each
  rw [amount, nsmul_eq_mul] at paidFees
  simp only [lift, Vector.getElem_ofFn, Fin.eta]
  change fees.sum + layoutWork n ≤ n * n * cellBudget n cap + layoutWork n
  exact Nat.add_le_add_right paidFees (layoutWork n)

theorem lift_paid {n : Nat} (paid : Adjacency n) (cut : Finset (Edge n)) (small : cut.card ≤ 1) :
    (lift paid cut).2 ≤ budget n :=
  lift_paid_at paid cut small

end DirectedFlowCutGap.MeasuredResidualLift
