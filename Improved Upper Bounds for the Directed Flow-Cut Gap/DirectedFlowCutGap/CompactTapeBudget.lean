import DirectedFlowCutGap.CompactFairCut

/-! A fair tape can be sized from the literal input length and confidence
alone. The allowance is common to the vertex and edge models. -/
namespace DirectedFlowCutGap.CompactTapeBudget
open BinaryArithmetic BinaryRational Polynomial
open EncodedEdgeLineInput (lineSize lineInput)
open FractionalCoverRawCore (inputWidth)

private theorem width {n b : ℕ} (row : FractionalCoverRawCore.RawRow n)
    (h : ∀ i : Fin n, row[i.val].num.size ≤ b ∧ row[i.val].den.size ≤ b) :
    inputWidth row ≤ b := by
  have fold (xs : List ℕ) (fit : ∀ x ∈ xs, x ≤ b) : xs.foldr max 0 ≤ b := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a xs ih =>
      rw [List.forall_mem_cons] at fit
      exact max_le fit.1 (ih fit.2)
  apply fold
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  exact max_le (h i).1 (h i).2

private theorem fields {n b : ℕ} {r : BinaryFractionalRows.Row n}
    (fits : ∀ q ∈ r.toList, StoredBounded q b) (i : Fin n) :
    let f := BinaryFractionalRows.get r i
    (value f.num).size ≤ b ∧ (value f.den).size ≤ b := by
  have mem : r[i.val] ∈ r.toList := by
    have hi : i.val < r.toList.length := by simp only [Vector.length_toList,i.isLt]
    simpa only [Vector.getElem_toList] using List.getElem_mem hi
  obtain ⟨a,c⟩ := fits _ mem
  exact ⟨(Nat.size_le.mpr (value_lt _)).trans a,(Nat.size_le.mpr (value_lt _)).trans c⟩

def allowance {R : Type*} [Semiring R] (x : R) : R :=
  let dim := x*2+x*x
  let r := 2*x*(x+4)
  let k := 4*r^2
  let draws := ((6*k)^3+2)*(2*(6*k)*(6*k))
  let e := (x+2)*x+1
  let q := e*((2*(x+1)+2*(dim+1)+3)*draws)
  2*(q*(q+(e+1))*(6*k*(6*k)+3*k+1))

theorem eval (x : ℕ) : (allowance X).eval x = allowance x := by
  simp only [allowance,eval_mul,eval_pow,eval_add,eval_X,eval_ofNat,eval_one]

private theorem fits {n d r b κ x : ℕ} (hn : n ≤ x) (hd : d ≤ x*2+x*x)
    (hr : r ≤ 2*x*(x+4)) (hb : b ≤ x+1) (hk : κ ≤ x) :
    2 * EncodedSolverBits.polynomial n d r b κ ≤ allowance x := by
  dsimp only [EncodedSolverBits.polynomial,EncodedUniformRounding.drawBound,allowance]
  gcongr

theorem vertex {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (s : Bits)
    (ok : EncodedVertexInput.parse s = some ⟨n,D⟩) :
    PhysicalPairedVertex.tapeBudget κ D ≤ allowance (s.length+κ) := by
  rw [← ChargedSourceAssembly.vertex_value] at ok
  obtain ⟨hn,_,h⟩ := ChargedSourceAssembly.vertex_dimensions ok
  have w : inputWidth (BinaryFractionalGuesses.decodeInput D).costs ≤ s.length := by
    apply width
    intro i
    change (BinaryFractionalRows.decodeRow D.costs)[i.val].num.size ≤ _ ∧
      (BinaryFractionalRows.decodeRow D.costs)[i.val].den.size ≤ _
    rw [BinaryFractionalRows.decodeRow,Vector.getElem_ofFn]
    exact fields h i
  have r : n ≤ 2*(s.length+κ)*(s.length+κ+4) := by nlinarith
  exact fits (by omega) (by omega) r (by omega) (by omega)

theorem edge {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (s : Bits)
    (ok : EncodedEdgeInput.parse s = some ⟨n,D⟩) :
    PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ≤ allowance (s.length+κ) := by
  rw [← ChargedSourceAssembly.edge_value] at ok
  obtain ⟨hn,_,h⟩ := ChargedSourceAssembly.edge_dimensions ok
  let G := EncodedEdgeInput.decodeInput D
  have widths (u v : Fin n) :
      G.costs[u.val][v.val].num.size ≤ s.length+1 ∧ G.costs[u.val][v.val].den.size ≤ s.length+1 := by
    obtain ⟨a,b⟩ := fields h (finProdFinEquiv (u,v))
    simp only [G,EncodedEdgeInput.decodeInput,Vector.getElem_ofFn,BinaryFractionalRows.decode_get]
    exact ⟨a.trans (Nat.le_succ _),b.trans (Nat.le_succ _)⟩
  have w : inputWidth (lineInput G).costs ≤ s.length+1 :=
    width _ (EncodedEdgeLineInput.lineInput_cost_width G (by omega) widths)
  have small : n ≤ s.length + κ := by omega
  have hd : lineSize n ≤ (s.length+κ)*2+(s.length+κ)*(s.length+κ) := by unfold lineSize; gcongr
  have hr : 2*n*(n+4) ≤ 2*(s.length+κ)*(s.length+κ+4) := by gcongr
  exact fits small hd hr (w.trans (by omega)) (by omega)

end DirectedFlowCutGap.CompactTapeBudget
