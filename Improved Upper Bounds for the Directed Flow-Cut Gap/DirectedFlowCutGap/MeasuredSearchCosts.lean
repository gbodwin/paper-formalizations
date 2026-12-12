import DirectedFlowCutGap.MeasuredSearchDraw

/-! Polynomial bounds for the shared masked search preparation
and for each visited node. The visit count is kept separate. -/
namespace DirectedFlowCutGap.MeasuredSearchCosts

open MeasuredDirectDemandMask (comparisonCap tableBudget forcedBudget)
open MeasuredDirectDemandClosure (packedChecksBudget packedChecksBudget_mono packedChecksBudget_eval)
open AddressedClosedBooleanMatrix (readBudget packBudget)
open AddressedShortcutMatrix (addressedFlagsBudget)

def array {R : Type*} [Semiring R] (n : R) := n^2+15*n+2

def addEdge {R : Type*} [Semiring R] (n : R) := n*n*(2*comparisonCap n+9)+array (n*n)

def sum {R : Type*} [Semiring R] (n B : R) := n*(2048*((n+1)*(B+1)+1)^2+4)+1

def shortest {R : Type*} [Semiring R] (n B : R) : R :=
  let W := n*(B+2)+1
  let relax := 2+4096*(W+B+3)^2+64
  let pass := n*((n+1)*relax+17)+1
  let rounds := n*(pass+6)+8
  let minimize := rounds+(n+1)*(2048*(n*(B+2)+2)^2+12)+8*n+9
  let visit := n*((8*n+27)+32)+32
  let search := n*(n*(visit+4)+5)+25*n+37
  let recover := search+n*(2+6)+sum n B+9
  minimize+recover+6

def setup {R : Type*} [Semiring R] (n B d r : R) : R :=
  let pair := shortest n B+2048*(n*(B+1)+2)^2+4
  let demands := n*n*(pair+6)+1+12*n*n+10*n+5
  let query := comparisonCap n + readBudget n + 2
  let order := addressedFlagsBudget n + packBudget n +
    (n*n*(d*(2*query+4)+(0+32))+1) + 2 + (n*n+1)
  demands+forcedBudget n d+(n*n*18+array (n*n))+order+(r*(addEdge n+1)+1)

theorem setup_eq (n B d r : ℕ) : StoredCorridorMaskedOracle.prepareBudget n B d r =
    setup n B d r := by rfl

theorem setup_mono {n B d r N U D R : ℕ} (v : n ≤ N) (b : B ≤ U) (h : d ≤ D) (l : r ≤ R) :
    setup n B d r ≤ setup N U D R := by
  have read := AddressedClosedBooleanMatrix.readBudget_mono v
  have pack := AddressedClosedBooleanMatrix.packBudget_mono v
  have flags := AddressedShortcutMatrix.addressedFlagsBudget_mono v
  simp only [setup,shortest,sum,forcedBudget,tableBudget,BinaryArrayBatch.childCeiling,
    addEdge,array,comparisonCap]
  gcongr

def lower {R : Type*} [Semiring R] (n width : R) :=
  let cell := 2*comparisonCap n+55+2048*(width+1)^2+3
  let twoHop := n*cell+array n+sum n width
  (n*n*15+array (n*n))+sum (n*n) width+twoHop+
    2048*((n*n*(width+1)+1)+(n*(width+1)+1)+1)^2+3

def price {R : Type*} [Semiring R] (n width : R) :=
  let size := (n*n*(width+1)+1)+(n*(width+1)+1)+2
  let keep := sum (n*n) width+lower n width+2048*(size+1)^2+4
  let merge := 2*sum (n*n) width+2048*(size+1)^2+4
  keep+merge

theorem price_le (n W : ℕ) : StoredCorridorMaskedSearch.priceNodeBudget n W ≤ price n W := by
  let left := n*n*(W+1)+1
  let right := n*(W+1)+1
  let size := left+right+2
  let fixedPart := n*n*15+array (n*n)+sum (n*n) W+
    (n*(2*comparisonCap n+55+2048*(W+1)^2+3)+array n+sum n W)
  let merge := 2*sum (n*n) W+2048*(size+1)^2+4
  let cost := fun t => sum (n*n) W+(fixedPart+2048*(t+1)^2+3)+2048*(size+1)^2+4+merge
  change cost (max left right) ≤ cost (left+right)
  have bound : max left right ≤ left+right := max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  unfold cost
  gcongr

def node {R : Type*} [Semiring R] (n B d : R) :=
  let check := tableBudget n 7+packedChecksBudget n d+2
  let mask := (n*n*15+array (n*n))+addEdge n
  1+2+1+price n (B+1)+2*check+mask

theorem node_le {n B d N U D : ℕ} (v : n ≤ N) (b : B ≤ U) (h : d ≤ D) :
    MeasuredAutomaticSearch.node n B d ≤ node N U D := by
  have close := packedChecksBudget_mono v h
  have p : StoredCorridorMaskedSearch.priceNodeBudget n (B+1) ≤ price N (U+1) := by
    refine (price_le ..).trans ?_
    simp only [price,lower,sum,array,comparisonCap]
    gcongr
  unfold MeasuredAutomaticSearch.node
  simp only [node,StoredCorridorMaskEvaluation.checkBudget,StoredCorridorMaskedSearch.maskNodeBudget,
    StoredCorridorCutMask.addEdgeBudget,EncodedRoundingInput.arrayBound,tableBudget,
    BinaryArrayBatch.childCeiling,addEdge,comparisonCap,array]
  gcongr

def query {R : Type*} [Semiring R] (n B d : R) :=
  n*n*(40*(B+2)^2)+array (n*n)+node n B d+10*(n*n)+5

theorem query_le {n B d N U D v V : ℕ} (dim : n ≤ N) (width : B ≤ U) (count : d ≤ D)
    (visits : v ≤ V) (pos : 1 ≤ V) : MeasuredAutomaticSearch.budget n B d v ≤ V*query N U D := by
  have nodeBound := node_le dim width count
  have lift (x : ℕ) : x ≤ V*x := Nat.le_mul_of_pos_left x pos
  let row := N*N*(40*(U+2)^2)+array (N*N)
  have base : n*n*(40*(B+2)^2)+EncodedRoundingInput.arrayBound (n*n) ≤ V*row := by
    refine le_trans ?_ (lift row)
    unfold EncodedRoundingInput.arrayBound row array
    gcongr
  have mask : 10*(n*n) ≤ V*(10*(N*N)) := le_trans (by gcongr) (lift _)
  unfold MeasuredAutomaticSearch.budget query
  rw [Nat.mul_add V _ 5,Nat.mul_add V _ (10*(N*N)),Nat.mul_add V _ (node N U D)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add base (Nat.mul_le_mul visits nodeBound))
    mask) (lift _)

theorem setup_eval (n B d r : Polynomial ℕ) (x : ℕ) :
    (setup n B d r).eval x = setup (n.eval x) (B.eval x) (d.eval x) (r.eval x) := by
  simp only [setup,shortest,sum,forcedBudget,tableBudget,BinaryArrayBatch.childCeiling,
    addEdge,array,comparisonCap,AddressedClosedBooleanMatrix.readBudget_eval,
    AddressedClosedBooleanMatrix.packBudget_eval,AddressedShortcutMatrix.addressedFlagsBudget_eval,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
    Polynomial.eval_zero,Polynomial.eval_one]

theorem query_eval (n B d : Polynomial ℕ) (x : ℕ) :
    (query n B d).eval x = query (n.eval x) (B.eval x) (d.eval x) := by
  simp only [query,node,price,lower,sum,array,addEdge,tableBudget,comparisonCap,
    BinaryArrayBatch.childCeiling,packedChecksBudget_eval,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_zero,Polynomial.eval_one]

end DirectedFlowCutGap.MeasuredSearchCosts
