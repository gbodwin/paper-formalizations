import DirectedFlowCutGap.MeasuredCheckedCorridor

/-! Materialize adaptive edge prices as raw rational rows. One setup
pass computes all gains. Price updates and the penalty for zero weights
use the binary operators and record their work. -/
namespace DirectedFlowCutGap.MeasuredCheckedPriceRows

open scoped NNRat BigOperators
open RawNonnegativeRational (Code)
open RationalExactEdgeOracle (Edge)
open BinaryEdgeFamilyArithmetic (Row read Fits sums sums_objective sums_bounds sums_paid sumBudget)
open BinaryVertexReductionArithmetic (batch batch_value batch_paid)
open RationalWeakFamily (factorRate penalizedCosts)
open NNRatStoredBounds (Bounded)

def observe {n : ℕ} (x : Row n) (e : Edge n) : ℚ≥0 := (read x e).value

def pack {n : ℕ} (w : Edge n → ℚ≥0) : Row n × ℕ :=
  batch fun i => (Code.ofNNRat (w (finProdFinEquiv.symm i)),4)

theorem pack_value {n : ℕ} (w : Edge n → ℚ≥0) : observe (pack w).1 = w := by
  funext e
  simp only [observe,pack,BinaryEdgeFamilyArithmetic.read,batch_value,Vector.getElem_ofFn,
    Fin.eta,Equiv.symm_apply_apply,Code.value_ofNNRat]

theorem pack_fit {n B : ℕ} (w : Edge n → ℚ≥0) (fields : ∀ e, Bounded (w e) B) :
    Fits (pack w).1 B := by
  intro i
  simp only [pack,batch_value,Vector.getElem_ofFn,Fin.eta]
  exact fields _

theorem pack_paid {n : ℕ} (w : Edge n → ℚ≥0) :
    (pack w).2 ≤ n*n*4+8*(n*n)+4 := batch_paid _ (fun _ => le_rfl)

def initial (n : ℕ) : Row n := Vector.replicate (n*n) Code.one

theorem initial_value (n : ℕ) : observe (initial n) = fun _ => 1 := by
  funext e
  simp only [observe,initial,BinaryEdgeFamilyArithmetic.read,Vector.getElem_replicate,Code.value_one]

theorem initial_fit (n : ℕ) : Fits (initial n) 0 := by
  intro i
  simpa only [initial,Vector.getElem_replicate] using Code.bounded_one

private def maximum (u v : Code) : Code × ℕ :=
  let test := BinaryRawRational.le u v
  (if test.1 then v else u,test.2+4)

private theorem maximum_value (u v : Code) : (maximum u v).1.value = max u.value v.value := by
  unfold maximum
  simp only [BinaryRawRational.le_value,Code.le_eq_true]
  split
  · rename_i h
    exact (max_eq_right h).symm
  · rename_i h
    exact (max_eq_left (le_of_not_ge h)).symm

private def cell (floor rate factor w : Code) : Code × ℕ :=
  let high := maximum floor w
  let prod := BinaryRawRational.mul high.1 factor
  let ratio := BinaryRawRational.div rate prod.1
  let gain := BinaryRawRational.add Code.one ratio.1
  (gain.1,high.2+prod.2+ratio.2+gain.2+5)

private theorem cell_value (floor rate factor w : Code) :
    (cell floor rate factor w).1.value =
      1+rate.value/(max floor.value w.value*factor.value) := by
  simp only [cell,BinaryRawRational.mul_value,BinaryRawRational.div_value,BinaryRawRational.add_value,
    Code.value_add,Code.value_mul,Code.value_one,Code.value_div,maximum_value]

def gains {n : ℕ} (w : Row n) (N b : ℕ) : Row n × ℕ :=
  let floor := BinaryRawRational.div Code.one (Code.ofNat N)
  let rate := BinaryRawRational.div (Code.ofNat b) (Code.ofNat (2*N))
  let row := batch fun i : Fin (n*n) => cell floor.1 rate.1 (Code.ofNat b) w[i.val]
  (row.1,floor.2+rate.2+row.2+5)

theorem gains_value {n : ℕ} (w : Row n) (N b : ℕ) (e : Edge n) :
    observe (gains w N b).1 e =
      1+factorRate N b/(max ((N : ℚ≥0)⁻¹) (observe w e)*(b : ℚ≥0)) := by
  simp only [gains,observe,BinaryEdgeFamilyArithmetic.read,batch_value,Vector.getElem_ofFn,
    cell_value,BinaryRawRational.div_value,Code.value_div,Code.value_one,Code.value_ofNat,
    one_mul,Nat.cast_mul,Nat.cast_ofNat,factorRate,div_eq_mul_inv]

private theorem nat_fit {x B : ℕ} (fit : x.size ≤ B) : (Code.ofNat x).Bounded B :=
  ⟨Nat.le_of_lt (Nat.size_le.mp fit),Nat.one_le_two_pow⟩

def gainWidth {R : Type*} [Semiring R] (B : R) : R := 4*B+1

def cellBudget {R : Type*} [Semiring R] (B : R) : R :=
  BinaryRawRational.budget B+4+BinaryRawRational.budget B+BinaryRawRational.budget (B+B)+
    BinaryRawRational.budget (4*B)+5

attribute [local irreducible] BinaryRawRational.mul BinaryRawRational.div BinaryRawRational.add
  BinaryRawRational.le in
private theorem cell_paid {B : ℕ} {floor rate factor w : Code} (f : floor.Bounded B)
    (r : rate.Bounded (B+B)) (a : factor.Bounded B) (q : w.Bounded B) :
    (cell floor rate factor w).1.Bounded (gainWidth B) ∧
    (cell floor rate factor w).2 ≤ cellBudget B := by
  have high : (maximum floor w).1.Bounded B := by
    simp only [maximum]
    split <;> assumption
  have p : (BinaryRawRational.mul (maximum floor w).1 factor).1.Bounded (B+B) := by
    rw [BinaryRawRational.mul_value]
    exact Code.bounded_mul high a
  have ratio : (BinaryRawRational.div rate (BinaryRawRational.mul (maximum floor w).1 factor).1).1.Bounded
      (4*B) := by
    rw [BinaryRawRational.div_value,show 4*B = B+B+(B+B) by omega]
    exact Code.bounded_div r p
  constructor
  · simp only [cell,BinaryRawRational.add_value,gainWidth]
    simpa only [Nat.zero_add] using Code.bounded_add Code.bounded_one ratio
  · have bill : (maximum floor w).2 ≤ BinaryRawRational.budget B+4 :=
      Nat.add_le_add_right (BinaryRawRational.le_paid f q) 4
    have times := BinaryRawRational.mul_paid high a
    have divide := BinaryRawRational.div_paid r p
    have plus := BinaryRawRational.add_paid (Code.bounded_mono Code.bounded_one (Nat.zero_le _)) ratio
    unfold cell cellBudget
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bill times) divide) plus) 5

def gainBudget {R : Type*} [Semiring R] (n B : R) : R :=
  BinaryRawRational.budget B+BinaryRawRational.budget B+(n*n*cellBudget B+8*(n*n)+4)+5

theorem gains_paid {n B N b : ℕ} {w : Row n} (fit : Fits w B)
    (nf : N.size ≤ B) (bf : b.size ≤ B) (df : (2*N).size ≤ B) :
    Fits (gains w N b).1 (gainWidth B) ∧ (gains w N b).2 ≤ gainBudget n B := by
  have floor : (BinaryRawRational.div Code.one (Code.ofNat N)).1.Bounded B := by
    rw [BinaryRawRational.div_value]
    simpa only [Nat.zero_add] using Code.bounded_div Code.bounded_one (nat_fit nf)
  have rate : (BinaryRawRational.div (Code.ofNat b) (Code.ofNat (2*N))).1.Bounded (B+B) := by
    rw [BinaryRawRational.div_value]
    exact Code.bounded_div (nat_fit bf) (nat_fit df)
  have each (i : Fin (n*n)) := cell_paid floor rate (nat_fit bf) (fit i)
  constructor
  · intro i
    simp only [gains,batch_value,Vector.getElem_ofFn]
    exact (each i).1
  · have first := BinaryRawRational.div_paid (Code.bounded_mono Code.bounded_one (Nat.zero_le _)) (nat_fit nf)
    have second := BinaryRawRational.div_paid (nat_fit bf) (nat_fit df)
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add first second)
      (batch_paid _ (fun i => (each i).2))) 5

private def updateCell (x g : Code) (hit : Bool) : Code × ℕ :=
  if hit then
    let prod := BinaryRawRational.mul x g
    (prod.1,prod.2+4)
  else (x,4)

def update {n : ℕ} (x g : Row n) (X : Finset (Edge n)) : Row n × ℕ :=
  batch fun i : Fin (n*n) => updateCell x[i.val] g[i.val] (decide (finProdFinEquiv.symm i ∈ X))

theorem update_value {n : ℕ} (x g : Row n) (X : Finset (Edge n)) (e : Edge n) :
    observe (update x g X).1 e = observe x e * (if e ∈ X then observe g e else 1) := by
  by_cases hit : e ∈ X
  · simp only [observe,update,BinaryEdgeFamilyArithmetic.read,batch_value,Vector.getElem_ofFn,
      Fin.eta,Equiv.symm_apply_apply,updateCell,decide_eq_true hit,ite_true,BinaryRawRational.mul_value,
      Code.value_mul,ite_eq_left hit]
  · simp only [observe,update,BinaryEdgeFamilyArithmetic.read,batch_value,Vector.getElem_ofFn,
      Fin.eta,Equiv.symm_apply_apply,updateCell,decide_eq_false hit,Bool.false_eq_true,ite_false,
      ite_eq_right hit,mul_one]

def updateBudget {R : Type*} [Semiring R] (n B : R) : R :=
  n*n*(BinaryRawRational.budget B+4)+8*(n*n)+4

theorem update_paid {n P G : ℕ} {x g : Row n} (px : Fits x P) (gg : Fits g G)
    (X : Finset (Edge n)) :
    Fits (update x g X).1 (P+G) ∧ (update x g X).2 ≤ updateBudget n (P+G) := by
  constructor
  · intro i
    simp only [update,batch_value,Vector.getElem_ofFn,updateCell]
    split
    · rw [BinaryRawRational.mul_value]
      exact Code.bounded_mul (px i) (gg i)
    · exact Code.bounded_mono (px i) (Nat.le_add_right ..)
  · apply batch_paid
    intro i
    unfold updateCell
    split
    · exact Nat.add_le_add_right (BinaryRawRational.mul_paid
        (Code.bounded_mono (px i) (Nat.le_add_right ..))
        (Code.bounded_mono (gg i) (Nat.le_add_left ..))) 4
    · exact Nat.le_add_left ..

private def choose (w x penalty : Code) : Code × ℕ :=
  let zero := BinaryRawRational.le w Code.zero
  (if zero.1 then penalty else x,zero.2+4)

private theorem choose_value (w x penalty : Code) :
    (choose w x penalty).1.value = if 0 < w.value then x.value else penalty.value := by
  simp only [choose,BinaryRawRational.le_value,Code.le_eq_true,Code.value_zero]
  split
  · rename_i h
    rw [ite_eq_right (not_lt_of_ge h)]
  · rename_i h
    rw [ite_eq_left (lt_of_not_ge h)]

def query {n : ℕ} (w x : Row n) (b : ℕ) : Row n × ℕ :=
  let total := sums w x
  let product := BinaryRawRational.mul (Code.ofNat b) total.1.objective
  let penalty := BinaryRawRational.add product.1 Code.one
  let row := batch fun i : Fin (n*n) => choose w[i.val] x[i.val] penalty.1
  (row.1,total.2+product.2+penalty.2+row.2+5)

theorem query_value {n : ℕ} (w x : Row n) (b : ℕ) :
    observe (query w x b).1 = penalizedCosts (observe w) b (observe x) := by
  funext e
  simp only [query,penalizedCosts,observe,BinaryEdgeFamilyArithmetic.read,batch_value,
    Vector.getElem_ofFn,choose_value,BinaryRawRational.add_value,BinaryRawRational.mul_value,
    Code.value_add,Code.value_mul,Code.value_ofNat,Code.value_one,sums_objective]
  rfl

def queryWidth {R : Type*} [Semiring R] (n B : R) : R := B+n*n*(2*B+1)+1

def queryBudget {R : Type*} [Semiring R] (n B : R) : R :=
  sumBudget n B+BinaryRawRational.budget (queryWidth n B)+BinaryRawRational.budget (queryWidth n B)+
    (n*n*(BinaryRawRational.budget B+4)+8*(n*n)+4)+5

attribute [local irreducible] sums BinaryRawRational.mul BinaryRawRational.add BinaryRawRational.le in
theorem query_paid {n B b : ℕ} {w x : Row n} (fit : Fits w B) (px : Fits x B) (bf : b.size ≤ B) :
    Fits (query w x b).1 (queryWidth n B) ∧ (query w x b).2 ≤ queryBudget n B := by
  let q := queryWidth n B
  have field : B ≤ q := by unfold q queryWidth; omega
  have factor := nat_fit bf
  have obj := (sums_bounds w x fit px).2
  let product := BinaryRawRational.mul (Code.ofNat b) (sums w x).1.objective
  have cost : product.1.Bounded (B+n*n*(2*B+1)) := by
    unfold product
    rw [BinaryRawRational.mul_value]
    exact Code.bounded_mul factor obj
  have pen : (BinaryRawRational.add product.1 Code.one).1.Bounded q := by
    rw [BinaryRawRational.add_value]
    simpa only [Nat.add_zero,q,queryWidth] using Code.bounded_add cost Code.bounded_one
  constructor
  · intro i
    simp only [query,batch_value,Vector.getElem_ofFn,choose]
    split
    · exact pen
    · exact Code.bounded_mono (px i) field
  · have first := sums_paid w x fit px
    have second := BinaryRawRational.mul_paid (Code.bounded_mono factor field)
      (Code.bounded_mono obj (by unfold q queryWidth; omega))
    have third := BinaryRawRational.add_paid (Code.bounded_mono cost (show B+n*n*(2*B+1) ≤ q by
      unfold q queryWidth; omega)) (Code.bounded_mono Code.bounded_one (Nat.zero_le _))
    unfold query queryBudget
    apply Nat.add_le_add_right
    apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add first second) third)
    apply batch_paid
    intro i
    exact Nat.add_le_add_right (BinaryRawRational.le_paid (fit i)
      (Code.bounded_mono Code.bounded_zero (Nat.zero_le _))) 4

end DirectedFlowCutGap.MeasuredCheckedPriceRows
