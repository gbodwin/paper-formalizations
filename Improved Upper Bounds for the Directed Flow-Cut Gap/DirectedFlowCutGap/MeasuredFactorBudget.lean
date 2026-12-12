import DirectedFlowCutGap.MeasuredCheckedFactorWire
import DirectedFlowCutGap.MeasuredAdaptiveBudgetArithmetic

/-! A uniform polynomial envelope for the recorded trial ledger.
The multiplier and the proposal cap enter by numeric value. -/
namespace DirectedFlowCutGap.MeasuredFactorBudget

open scoped NNRat
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open MeasuredCheckedFactorWire (Oracle run budget trialsBudget)
open MeasuredCheckedCorridor (rounds fieldCap query)
open MeasuredRescaleWire (unpack unpackBudget)
open RationalWeakFamily (factorRounds_le_of_floorScale edgeMagnitude)
open MeasuredAdaptiveBudgetArithmetic (total totalWidth total_value total_width)
open RawNonnegativeRational (Code)

private def depth {R : Type*} [Semiring R] (N B : R) : R := N+(1+B+N+1)+2

private theorem depth_bound (N B : ℕ) (W : Code) (fit : W.Bounded B) :
    (⌈edgeMagnitude N W.value⌉₊).size ≤ depth N B := by
  have twice : (Code.ofNat 2).Bounded 1 := ⟨by decide,by decide⟩
  have whole : (Code.ofNat N).Bounded N := ⟨N.lt_two_pow_self.le,Nat.one_le_two_pow⟩
  let magnitude := (Code.ofNat N).mul (((Code.ofNat 2).mul W).add (Code.ofNat N))
  have bound : magnitude.Bounded (N+(1+B+N+1)) :=
    Code.bounded_mul whole (Code.bounded_add (Code.bounded_mul twice fit) whole)
  have exactValue : magnitude.value = edgeMagnitude N W.value := by simp [magnitude,edgeMagnitude]
  have small : magnitude.ceil ≤ 2^(N+(1+B+N+1)+1) := by
    unfold Code.ceil
    exact ((Nat.div_le_self ..).trans (Nat.sub_le ..)).trans (Code.ceiling_intermediate bound)
  rw [← exactValue,← Code.ceil_eq]
  exact (Nat.size_le_size small).trans_eq Nat.size_pow

private def totalCap {R : Type*} [Semiring R] (x : R) := x*x*(x+2)+1
private def roundCap {R : Type*} [Semiring R] (x : R) :=
  2*(x*x)*depth (x*(x*x)) (totalCap x)+1

theorem rounds_bound {n a m input x : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input)
    (dim : n ≤ x) (pos : 0 < a) (inside : a ≤ n) (scale : m ≤ x) (fields : input ≤ x) :
    rounds A w a m ≤ roundCap x := by
  let B := RationalQuadraticCorridorGuard.corridorAdjacency A w a
  have aBound := inside.trans dim
  have size : n*(a*m) ≤ x*(x*x) := by gcongr
  have length : n*(a*m) ≤ x*x*(5*a) := by
    calc
      _ = n*m*a := by ring
      _ ≤ x*x*(5*a) := by gcongr; omega
  have width : totalWidth n input ≤ totalCap x := by unfold totalWidth totalCap; gcongr
  have mag := depth_bound (n*(a*m)) _ (total B w).1 (total_width B w fit)
  rw [total_value] at mag
  refine (factorRounds_le_of_floorScale (by omega : 0 < 5*a) length _).trans ?_
  unfold roundCap
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  refine mag.trans ?_
  unfold depth
  gcongr

private def stored {R : Type*} [Semiring R] (x : R) := x*x+1+x*x+x
private def step {R : Type*} [Semiring R] (x : R) :=
  5*x+2*(x*(x*x))+(stored x+x*(x*x)+5*x)+1
private def field {R : Type*} [Semiring R] (x : R) :=
  stored x+((x*x+1)*(step x*roundCap x+stored x+1)+5*x+1)+5*x

private theorem small_size {n x : ℕ} (le : n ≤ x) : n.size ≤ x :=
  (Nat.size_le.mpr n.lt_two_pow_self).trans le

private theorem stored_le {a m input x : ℕ} (parameter : a ≤ x) (scale : m ≤ x)
    (fields : input ≤ x) : RationalClippedInputWidths.width (a*m) input ≤ stored x := by
  have sz := small_size (show a*m ≤ x*x by gcongr)
  unfold RationalClippedInputWidths.width stored
  gcongr

theorem field_bound {n a m input x : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input)
    (dim : n ≤ x) (pos : 0 < a) (inside : a ≤ n) (scale : m ≤ x) (fields : input ≤ x) :
    fieldCap A w a m input ≤ field x := by
  have aBound := inside.trans dim
  have h₁ := small_size (show 5*a ≤ 5*x by gcongr)
  have h₂ := small_size (show n*(a*m) ≤ x*(x*x) by gcongr)
  have h₃ := small_size (show 2*(n*(a*m)) ≤ 2*(x*(x*x)) by gcongr)
  have saved := stored_le aBound scale fields
  have choice := max_le (saved.trans (Nat.le_add_right _ (x*(x*x))))
    (h₂.trans (Nat.le_add_left _ _))
  have steps : RationalClippedQueryWidths.stepWidth (n*(a*m)) (5*a)
      (RationalClippedInputWidths.width (a*m) input) ≤ step x := by
    unfold RationalClippedQueryWidths.stepWidth step
    gcongr
  have count := rounds_bound A w fit dim pos inside scale fields
  unfold fieldCap query RationalClippedQueryWidths.queryWidth field
  gcongr

private def graphDecode {R : Type*} [Semiring R] (n span : R) : R :=
  (35*span+39+(3*(span*(128*(span+1)^2+5)+1)+16*(3*span+1)))+(20*n*n+12*n+8)+5

private def column {R : Type*} [Semiring R] (n width : R) : R :=
  n*(n*((n+1)*(2+4096*(n*(width+2)+1+width+3)^2+64)+17)+1+6)+8+
    n*((n+1)*(2048*(n*(width+2)+2)^2+12)+1)+n+1

private def prepare {R : Type*} [Semiring R] (n B : R) : R :=
  n*column n B+n+1+(n*n*(2048*(n*(B+2)+2)^2+7)+1)

private def mask {R : Type*} [Semiring R] (n : R) : R :=
  let address := 544*(n+1)^2+32*(2*n+2)+4
  528*(n+1)^2+(n*n*(address+BinaryPayloadTrie.writeBudget (n*n) 1+6)+2)+
    n*n*(address+BinaryPayloadTrie.readBudget (n*n) 1+4)+4*n*n+n+4

private def price {R : Type*} [Semiring R] (n B : R) : R :=
  3*(n*n*4+8*(n*n)+4)+2*BinaryEdgeFamilyArithmetic.sumBudget n B+
    2*BinaryRawRational.budget (B+n*n*(2*B+1))+6

private def proposal {R : Type*} [Semiring R] (n B : R) : R :=
  mask n+n*n*40+MeasuredDirectDemandClosure.packedChecksBudget n (n*n)+price n B+6

private def attempt {R : Type*} [Semiring R] (x : R) : R :=
  prepare x (stored x+1)+roundCap x*(x+x*x+proposal x (field x)+3)+3

private def envelope {R : Type*} [Semiring R] (x : R) : R :=
  graphDecode x x+x*attempt x+5

private theorem decode_le {n input x : ℕ} (dim : n ≤ x) (fields : input ≤ x) :
    unpackBudget n input ≤ graphDecode x x := by
  change graphDecode n input ≤ _
  unfold graphDecode
  gcongr

private theorem prepare_le {n B x D : ℕ} (dim : n ≤ x) (fields : B ≤ D) :
    MeasuredCorridorProposal.preparationBudget n B ≤ prepare x D := by
  change prepare n B ≤ _
  unfold prepare column
  gcongr

private theorem price_le {n B x D : ℕ} (dim : n ≤ x) (fields : B ≤ D) :
    price n B ≤ price x D := by
  unfold price BinaryEdgeFamilyArithmetic.sumBudget BinaryRawRational.budget
    BinaryVertexReductionArithmetic.aggregateWidth
  gcongr

private theorem proposal_le {n B x D : ℕ} (dim : n ≤ x) (fields : B ≤ D) :
    MeasuredCorridorProposal.budget n B ≤ proposal x D := by
  have masked : mask n ≤ mask x := MeasuredGroupedCutMask.maskBudget_mono dim
  have tested := MeasuredDirectDemandClosure.packedChecksBudget_mono dim (Nat.mul_le_mul dim dim)
  have priced := price_le dim fields
  change proposal n B ≤ _
  unfold proposal
  gcongr

theorem trials_bound {n m input cap x : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input)
    (dim : n ≤ x) (scale : m ≤ x) (fields : input ≤ x) (fee : cap ≤ x) :
    trialsBudget A w m input cap ≤ x*attempt x := by
  have allow : max cap (n*n) ≤ x+x*x :=
    max_le (fee.trans (Nat.le_add_right ..)) ((Nat.mul_le_mul dim dim).trans (Nat.le_add_left ..))
  calc
    _ ≤ ∑ _i ∈ Finset.range n, attempt x := by
      apply Finset.sum_le_sum
      intro i present
      have bounded : i+1 ≤ n := Finset.mem_range.mp present
      have count := rounds_bound A w fit dim (Nat.succ_pos i) bounded scale fields
      have start := prepare_le dim (Nat.add_le_add_right (stored_le (bounded.trans dim) scale fields) 1)
      have each := proposal_le dim (field_bound A w fit dim (Nat.succ_pos i) bounded scale fields)
      unfold MeasuredCheckedCorridor.budget attempt
      gcongr
    _ = n*attempt x := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ dim

open Polynomial in
noncomputable def ledgerPolynomial : Polynomial ℕ := envelope X

private theorem eval (x : ℕ) : ledgerPolynomial.eval x = envelope x := by
  simp only [ledgerPolynomial,envelope,graphDecode,attempt,prepare,column,stored,roundCap,
    depth,totalCap,proposal,field,step,mask,BinaryPayloadTrie.writeBudget,BinaryPayloadTrie.readBudget,
    MeasuredDirectDemandClosure.packedChecksBudget_eval,price,BinaryEdgeFamilyArithmetic.sumBudget,
    BinaryRawRational.budget,BinaryVertexReductionArithmetic.aggregateWidth,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_one]

theorem budget_bound (source multiplier : Bits) (cap : ℕ) {x : ℕ}
    (fields : source.length ≤ x) (scale : value multiplier ≤ x) (fee : cap ≤ x) :
    budget source multiplier cap ≤ ledgerPolynomial.eval x := by
  rw [eval]
  unfold budget envelope
  cases parsed : unpack source with
  | none =>
    simp only [Option.map_none,Option.getD_none]
    exact Nat.add_le_add_right (Nat.add_le_add (decode_le (Nat.zero_le _) fields) (Nat.zero_le _)) _
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    simp only [Option.map_some,Option.getD_some]
    obtain ⟨size,fit⟩ := MeasuredRescaleWire.unpack_fields parsed
    have dim := size.trans fields
    exact Nat.add_le_add_right (Nat.add_le_add (decode_le dim fields)
      (trials_bound A w fit dim scale fields fee)) _

theorem run_polynomial (source multiplier : Bits) (oracle : Oracle) {cap : ℕ}
    (paid : ∀ n B q b c, (oracle n B q b c).2 ≤ cap) :
    (run source multiplier oracle).2 ≤ ledgerPolynomial.eval (source.length+value multiplier+cap) := by
  apply (MeasuredCheckedFactorWire.run_paid source multiplier oracle (cap := cap) ?_).trans
  · exact budget_bound source multiplier cap (by omega) (by omega) (by omega)
  · intro n A w _ m a _ _ _ c _
    exact paid ..

def emptyProposal : Oracle := fun _ _ _ _ _ => (⟨[],by simp⟩,0)

theorem unit_polynomial (source : Bits) :
    (run source [true] emptyProposal).2 ≤ ledgerPolynomial.eval (source.length+1) := by
  exact run_polynomial source [true] emptyProposal (cap := 0) (fun _ _ _ _ _ => le_rfl)

end DirectedFlowCutGap.MeasuredFactorBudget
