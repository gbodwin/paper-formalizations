import DirectedFlowCutGap.MeasuredResidualRounds
import DirectedFlowCutGap.BinaryRationalNormalize

/-! Make the threshold and scale once per trial. Compare the literal
fields and normalize every retained product before encoding. This
preserves the exact stored representation as well as the value. -/
namespace DirectedFlowCutGap.MeasuredClippedWeights

open scoped NNRat
open RawNonnegativeRational (Code)
open BinaryRational (Fraction StoredBounded)
open RationalTunableEdgeFamily (cutoff scale adjusted processed)
open RationalEdgeThresholds (Weights)
open MeasuredFactorRounds (nat_bound)
open BinaryRationalNormalize (normalize normalize_value normalize_width normalize_paid)
open BinaryArrayBatch (runWithChildWork runWithChildWork_paid runWithChildWork_value
  childCeiling childBudget_le)
open MeasuredDirectDemandMask (tableBudget)

def factors (n k : ℕ) : (Code × Code) × ℕ :=
  let next := BinaryRawRational.add (Code.ofNat k) Code.one
  let bottom := BinaryRawRational.mul (Code.ofNat n) next.1
  let limit := BinaryRawRational.div Code.one bottom.1
  let ratio := BinaryRawRational.div next.1 (Code.ofNat k)
  ((limit.1,ratio.1),next.2+bottom.2+limit.2+ratio.2+4)

theorem factors_eq (n k : ℕ) :
    (factors n k).1.1.value = cutoff n k ∧ (factors n k).1.2.value = scale k := by
  simp only [factors,BinaryRawRational.add_value,BinaryRawRational.mul_value,
    BinaryRawRational.div_value,Code.value_add,Code.value_mul,Code.value_div,
    Code.value_ofNat,Code.value_one,cutoff,scale,one_div,and_self]

def width {R : Type*} [Semiring R] (B : R) := B+B+1

def factorBudget {R : Type*} [Semiring R] (B : R) := 4*BinaryRawRational.budget (width B)+4

theorem factors_paid {n k B : ℕ} (vn : n.size ≤ B) (pk : k.size ≤ B) :
    (factors n k).1.1.Bounded (width B) ∧ (factors n k).1.2.Bounded (width B) ∧
    (factors n k).2 ≤ factorBudget B := by
  have nf := Code.bounded_mono (nat_bound n) vn
  have kf := Code.bounded_mono (nat_bound k) pk
  have nx := Code.bounded_add kf Code.bounded_one
  have bot := Code.bounded_mul nf nx
  have lim := Code.bounded_div Code.bounded_one bot
  have ratio := Code.bounded_div nx kf
  have nw := Code.bounded_mono nf (show B ≤ width B by unfold width; omega)
  have kw := Code.bounded_mono kf (show B ≤ width B by unfold width; omega)
  have ow := Code.bounded_mono Code.bounded_one (Nat.zero_le (width B))
  have xw := Code.bounded_mono nx (show B+0+1 ≤ width B by unfold width; omega)
  have bw := Code.bounded_mono bot (show B+(B+0+1) ≤ width B by unfold width; omega)
  have a := BinaryRawRational.add_paid kw ow
  have b := BinaryRawRational.mul_paid nw xw
  have c := BinaryRawRational.div_paid ow bw
  have d := BinaryRawRational.div_paid xw kw
  simp only [factors,BinaryRawRational.add_value,BinaryRawRational.mul_value,
    BinaryRawRational.div_value,factorBudget]
  exact ⟨Code.bounded_mono lim (by unfold width; omega),
    Code.bounded_mono ratio (by unfold width; omega),by omega⟩

def cell (p : Code × Code) (f : Fraction) : Fraction × ℕ :=
  let q := BinaryRawRational.decode f
  let tiny := BinaryRawRational.le q.1 p.1
  if tiny.1 then (BinaryRational.zero,q.2+tiny.2+3)
  else
    let product := BinaryRawRational.mul p.2 q.1
    let canon := normalize product.1
    let out := BinaryRawRational.encode canon.1
    (out.1,q.2+tiny.2+product.2+canon.2+out.2+6)

theorem cell_eq (n k : ℕ) (f : Fraction) :
    (cell (factors n k).1 f).1 =
      (BinaryRawRational.encode (Code.ofNNRat (adjusted (n := n) k (BinaryRational.decode f).value))).1 := by
  obtain ⟨limit,ratio⟩ := factors_eq n k
  simp only [cell,BinaryRawRational.decode_value,BinaryRawRational.le_value,Code.le_eq_true,
    limit,BinaryRawRational.mul_value,normalize_value,Code.value_mul,ratio,adjusted]
  split <;> rfl

def cellBudget {R : Type*} [Semiring R] (B : R) :=
  let full := width B+B
  40*(B+1)^2+BinaryRawRational.budget (width B)+BinaryRawRational.budget (width B)+
    BinaryRationalNormalize.budget full+40*(full+2)^2+6

theorem cell_paid {f : Fraction} {p : Code × Code} {B : ℕ}
    (lo : p.1.Bounded (width B)) (hi : p.2.Bounded (width B)) (fit : StoredBounded f B) :
    (cell p f).2 ≤ cellBudget B := by
  have raw := BinaryFractionalRows.stored_raw_bound fit
  have wide := Code.bounded_mono raw (show B ≤ width B by unfold width; omega)
  have product := Code.bounded_mul hi raw
  have a := BinaryRawRational.decode_paid fit
  have b := BinaryRawRational.le_paid wide lo
  have c := BinaryRawRational.mul_paid hi wide
  have d := normalize_paid product
  have e := BinaryRawRational.encode_paid (normalize_width product)
  simp only [cell,BinaryRawRational.decode_value,BinaryRawRational.mul_value,cellBudget]
  split <;> dsimp only <;> omega

def table {n : ℕ} (p : Code × Code) (w : Weights n) : Weights n × ℕ :=
  let rows := runWithChildWork fun s : Fin n =>
    let row := runWithChildWork fun t : Fin n =>
      let out := cell p w[s.val][t.val]
      ((out.1,0),out.2)
    ((row.1.1,0),row.2)
  (rows.1.1,rows.2)

def run {n : ℕ} (w : Weights n) (k : ℕ) : Weights n × ℕ :=
  let p := factors n k
  let out := table p.1 w
  (out.1,p.2+out.2+2)

theorem run_eq {n : ℕ} (w : Weights n) (k : ℕ) : (run w k).1 = processed k w := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [run,table,runWithChildWork_value,Vector.getElem_ofFn,cell_eq,processed,
    RationalEdgeDecomposition.weightQ,BinaryFractionalWalkOracle.decodeCost,RationalEdgeThresholds.cost]

def budget {R : Type*} [Semiring R] (n B : R) := factorBudget B+tableBudget n (cellBudget B)+2

set_option maxHeartbeats 700000 in
attribute [local irreducible] cell factors runWithChildWork in
theorem run_paid {n k B : ℕ} (w : Weights n) (vn : n.size ≤ B) (pk : k.size ≤ B)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] B) :
    (run w k).2 ≤ budget n B := by
  obtain ⟨lo,hi,fee⟩ := factors_paid vn pk
  let observe := fun s t : Fin n => cell (factors n k).1 w[s.val][t.val]
  let entry (s t : Fin n) := (((observe s t).1,0),(observe s t).2)
  let fillRow (s : Fin n) := runWithChildWork (entry s)
  have row (s : Fin n) : (fillRow s).2 ≤ childCeiling n 0 (cellBudget B) :=
    (runWithChildWork_paid (cap := 0) (childCap := cellBudget B) (entry s) (fun _ => le_rfl)
      (fun t => cell_paid (p := (factors n k).1) lo hi (fit s t))).trans (childBudget_le n 0 _)
  let fill (s : Fin n) := (((fillRow s).1.1,0),(fillRow s).2)
  have paid := (runWithChildWork_paid (cap := 0) (childCap := childCeiling n 0 (cellBudget B))
    fill (fun _ => le_rfl) row).trans (childBudget_le n 0 _)
  exact Nat.add_le_add_right (Nat.add_le_add fee paid) 2

end DirectedFlowCutGap.MeasuredClippedWeights
