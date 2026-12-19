import DirectedFlowCutGap.CompactPrefixProbe

/-! The actual prefix is minimal and never exceeds the input-specific
tree bound. All retries together have polynomial recorded work. -/
namespace DirectedFlowCutGap.CompactPrefixBudget
open BinaryArithmetic (Bits value)
open FiniteDrawTrees (Within)
open LazyFairBitTrees (Binary)
open CompactCanonicalOutput (Fits)
open CompactPrefixLoop (Probe run vertex edge)
open CompactPrefixLaw (Agrees)
open CompactPrefixCost (rate First cost)
open CompactFairWord (coin)
open CompactFreshBits (Report)
open CompactTapeRequest (formula request price)
open BinaryBudgetExpression (widthCoefficient costCoefficient)
open CompactTapeBudget (allowance)
open PairedFrameCodec (limit)
open Polynomial

noncomputable def budget (p : Polynomial ℕ) :=
  price (C (costCoefficient formula)) X + 4 +
    (allowance X + 1) * (p + 64*(C (widthCoefficient formula)*(X+1+1)+1) +
      4*allowance X + 32)

attribute [local irreducible] formula allowance in
private theorem bound {A : Type} (s k : Bits) (p : Polynomial ℕ) (n depth : ℕ)
    (probe : Probe) (encode : A → Bits → Bits) (tree : FiniteDrawTrees.Tree A)
    (binary : Binary tree) (within : Within depth tree) (agree : Agrees probe encode [] tree)
    (enough : depth ≤ allowance (s.length+value k))
    (short : ∀ a, (encode a []).length ≤ limit n)
    (fee : ∀ t : Bits, t.length ≤ allowance (s.length+k.length+value k) →
      Fits (probe t).1 (limit n) → (probe t).2 ≤ p.eval (s.length+k.length+value k))
    (r : Report) (mem : r ∈ (run coin probe s k).support) :
    First probe r ∧ r.tape.length ≤ depth ∧ r.work ≤ (budget p).eval (s.length+k.length+value k) := by
  let x := s.length+k.length+value k
  have large : s.length+value k ≤ x := by unfold x; omega
  have wide : s.length+k.length ≤ x := by unfold x; omega
  have cap : depth ≤ allowance x := by
    apply enough.trans
    rw [← CompactTapeBudget.eval,← CompactTapeBudget.eval x]
    exact PhysicalIntegerRoundingCost.eval_mono _ large
  obtain ⟨num,width,charged⟩ := CompactTapeRequest.spec s k
  have w : (request s k).1.length ≤ widthCoefficient formula*(x+1+1) := width.trans (by gcongr)
  have start : (request s k).2 ≤ price (costCoefficient formula) x :=
    charged.trans (by unfold price; gcongr)
  obtain ⟨_,len,out,someResult,minimal,work⟩ :=
    cost probe encode tree binary fee short (request s k).1 [] ((request s k).2+4) depth
      w (by rw [List.length_nil,Nat.zero_add]; exact cap) (by rw [num]; exact enough)
      within agree r mem
  simp only [List.length_nil,Nat.zero_add,Nat.sub_zero] at len work
  refine ⟨⟨out,someResult,fun m => minimal m (Nat.zero_le m)⟩,len,work.trans ?_⟩
  change _ ≤ (budget p).eval x
  have actual := len.trans cap
  simp only [budget,price,eval_add,eval_mul,eval_ofNat,eval_one,eval_pow,eval_X,eval_C,
    CompactTapeBudget.eval]
  exact Nat.add_le_add (Nat.add_le_add_right start 4)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right actual 1))

theorem paired : ∃ p : Polynomial ℕ, ∀ s k : Bits,
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n), EncodedVertexInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (vertex coin s k).support, First (CompactBinarySolver.vertex s k) r ∧
        r.tape.length ≤ PhysicalPairedVertex.tapeBudget (value k) D ∧
        r.work ≤ p.eval (s.length+k.length+value k)) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n), EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (edge coin s k).support, First (CompactBinarySolver.edge s k) r ∧
        r.tape.length ≤ PhysicalPairedEdge.tapeBudget (value k) (EncodedEdgeInput.decodeInput D) ∧
        r.work ≤ p.eval (s.length+k.length+value k)) := by
  obtain ⟨p,hp⟩ := CompactPrefixProbe.paired
  refine ⟨budget p,fun s k => ?_⟩
  constructor
  · intro n D parsed
    have sz := (ChargedSourceAssembly.vertex_dimensions
      ((ChargedSourceAssembly.vertex_value s).trans parsed)).1
    exact bound s k p n _ _ _ _ (PhysicalPairedVertex.tree_binary (value k) D)
      (PhysicalPairedVertex.tree_within _ D) (CompactPrefixFrames.vertex_probe s k D parsed)
      (CompactTapeBudget.vertex _ D s parsed) CompactPrefixProbe.shortV
      (fun t ht => (hp s k n sz t ht).1)
  · intro n D parsed
    let G := EncodedEdgeInput.decodeInput D
    have sz := (ChargedSourceAssembly.edge_dimensions
      ((ChargedSourceAssembly.edge_value s).trans parsed)).1
    exact bound s k p n _ _ _ _ (PhysicalPairedEdge.tree_binary (value k) G)
      (PhysicalPairedEdge.tree_within _ G) (CompactPrefixFrames.edge_probe s k D parsed)
      (CompactTapeBudget.edge _ D s parsed) CompactPrefixProbe.shortE
      (fun t ht => (hp s k n sz t ht).2)

end DirectedFlowCutGap.CompactPrefixBudget
