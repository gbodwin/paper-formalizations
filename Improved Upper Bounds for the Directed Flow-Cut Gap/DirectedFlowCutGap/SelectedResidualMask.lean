import DirectedFlowCutGap.DefaultDrawProjection
import DirectedFlowCutGap.MeasuredResidualLift

/-! Build the output mask directly from the selected residual cut.
For cells covered by the paid mask, skip residual membership. -/
namespace DirectedFlowCutGap.SelectedResidualMask

open BinaryFractionalWalkOracle (Adjacency adjacent)
open RationalExactEdgeOracle (Edge)
open MeasuredCommonArcs (maskSupport mem_maskSupport)
open MeasuredPathMembership (arcComparisonWork)
open MeasuredDirectDemandMask (table table_cell table_paid tableBudget)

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

variable {n : ℕ}

def cell (paid : Adjacency n) (residual : Finset (Edge n)) (s t : Fin n) : Bool × ℕ :=
  let payment := adjacent paid s t
  if payment.1 then (true,payment.2+2)
  else
    let hit := search residual (s,t)
    (hit.1,payment.2+hit.2+3)

def build (paid : Adjacency n) (cut : Finset (Edge n)) : Adjacency n × ℕ :=
  table (cell paid cut)

theorem build_eq (paid : Adjacency n) (cut : Finset (Edge n)) :
    (build paid cut).1 = DirectDemandWire.mask (cut ∪ maskSupport paid) := by
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro t ht
  rw [build, table_cell _ ⟨s,hs⟩ ⟨t,ht⟩]
  apply Bool.eq_iff_iff.mpr
  simp only [cell,adjacent,EncodedArrayStorage.readCallback,DirectDemandWire.mask,
    Vector.getElem_ofFn,decide_eq_true_eq,Finset.mem_union,mem_maskSupport]
  by_cases h : paid[s][t] = true <;> simp [h,search_value]

def budget {R : Type*} [Semiring R] (x : R) :=
  tableBudget x (x*x*(2*(32*(x+1)^2+16*(x+1))+2+4)+22)

theorem build_paid (paid : Adjacency n) (cut : Finset (Edge n)) :
    (build paid cut).2 ≤ budget n := by
  apply table_paid
  intro s t
  have dim : n.size ≤ n := Nat.size_le.mpr n.lt_two_pow_self
  have count : cut.card ≤ n*n := (Finset.card_le_univ _).trans_eq (by simp [Edge])
  have upper : cut.card*(arcComparisonWork n.size+4) ≤ n*n*(2*(32*(n+1)^2+16*(n+1))+2+4) := by
    unfold arcComparisonWork MeasuredPathMembership.vertexComparisonWork
    gcongr
  have test := search_paid cut (s,t)
  have amount : (adjacent paid s t).2 = 18 := rfl
  by_cases h : (adjacent paid s t).1 = true
  · simp only [cell,ite_eq_left h,amount]; omega
  · simp only [cell,ite_eq_right h,amount]; omega

theorem budget_mono {x y : ℕ} (le : x ≤ y) : budget x ≤ budget y := by
  unfold budget tableBudget BinaryArrayBatch.childCeiling
  gcongr

theorem budget_eval (p : Polynomial ℕ) (x : ℕ) : (budget p).eval x = budget (p.eval x) := by
  simp only [budget,tableBudget,BinaryArrayBatch.childCeiling,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_zero,Polynomial.eval_one]

end DirectedFlowCutGap.SelectedResidualMask
