import DirectedFlowCutGap.CompactTapeBudget
import DirectedFlowCutGap.BinaryBudgetExpression

/-! Determine the common fair-tape length from the literal source and a
binary confidence word. The size computation scans the source itself.
Only a fixed expression and binary operations enter the algorithm. -/
namespace DirectedFlowCutGap.CompactTapeRequest
open BinaryArithmetic BinaryBudgetExpression Polynomial

def count : Bits → Bits × ℕ
  | [] => ([],1)
  | _::xs =>
    let r := count xs
    let z := add true r.1 []
    (z.1,r.2+z.2+4)

theorem count_spec (xs : Bits) :
    value (count xs).1 = xs.length ∧ (count xs).1.length ≤ xs.length ∧
    (count xs).2 ≤ 20*(xs.length+1)^2 := by
  induction xs with
  | nil => simp [count,value]
  | cons _ xs ih =>
    obtain ⟨a,b,c⟩ := add_spec true (count xs).1 []
    simp only [count,List.length_cons]
    simp only [List.length_nil,Nat.max_zero,value,Bool.toNat_true,ih.1,Nat.add_zero] at a b c
    exact ⟨a,by omega,by nlinarith [ih.2.1,ih.2.2]⟩

private def lit (k : ℕ) : Expr := .literal k.bits

def formula : Expr :=
  let x := Expr.input 0
  let dim := Expr.plus (.times x (lit 2)) (.times x x)
  let r := Expr.times (.times (lit 2) x) (.plus x (lit 4))
  let k := Expr.times (lit 4) (.times r r)
  let m := Expr.times (lit 6) k
  let draws := Expr.times (.plus (.times (.times m m) m) (lit 2))
    (.times (.times (lit 2) m) m)
  let e := Expr.plus (.times (.plus x (lit 2)) x) (lit 1)
  let w := Expr.plus (.plus (.times (lit 2) (.plus x (lit 1)))
    (.times (lit 2) (.plus dim (lit 1)))) (lit 3)
  let q := Expr.times e (.times w draws)
  .times (lit 2) (.times (.times q (.plus q (.plus e (lit 1))))
    (.plus (.plus (.times m m) (.times (lit 3) k)) (lit 1)))

theorem formula_value (x : ℕ) :
    denote (fun _ => x) formula = CompactTapeBudget.allowance x := by
  simp only [formula,lit,denote,value_bits,CompactTapeBudget.allowance,pow_succ,pow_zero,one_mul]

def request (s confidence : Bits) : Bits × ℕ :=
  let a := count s
  let b := add false a.1 confidence
  let c := evaluate (fun _ => b.1) formula
  (c.1,a.2+b.2+c.2+8)

def price {R : Type*} [Semiring R] (factor l : R) :=
  20*(l+1)^2+16*(l+1)+factor*(l+1+1)^2+8

attribute [local irreducible] formula in
theorem spec (s confidence : Bits) :
    let l := s.length + confidence.length
    value (request s confidence).1 = CompactTapeBudget.allowance (s.length+value confidence) ∧
    (request s confidence).1.length ≤ widthCoefficient formula*(l+1+1) ∧
    (request s confidence).2 ≤ price (costCoefficient formula) l := by
  let a := count s
  let b := add false a.1 confidence
  let l := s.length + confidence.length
  obtain ⟨c,w,q⟩ := count_spec s
  obtain ⟨v,k,h⟩ := add_spec false a.1 confidence
  have fit : max a.1.length confidence.length ≤ l := by unfold a l; omega
  have bs : b.1.length ≤ l+1 := k.trans (Nat.add_le_add_right fit _)
  obtain ⟨width,fee⟩ := evaluate_bounds (fun _ => b.1) formula (l+1) (fun _ => bs)
  have val : value b.1 = s.length + value confidence := by
    simpa only [a,c,Bool.toNat_false,Nat.add_zero] using v
  have first : a.2 ≤ 20*(l+1)^2 := q.trans (by unfold l; gcongr; omega)
  have second : b.2 ≤ 16*(l+1) := h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right fit 1))
  refine ⟨?_,width,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add first second) fee) 8⟩
  change value (evaluate (fun _ => b.1) formula).1 = _
  rw [evaluate_value,formula_value,val]

end DirectedFlowCutGap.CompactTapeRequest
