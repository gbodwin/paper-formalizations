import DirectedFlowCutGap.CompactPrefixBudget

/-! Reject malformed sources before computing the tape cap or
requesting a single random bit. The test uses the charged wire parser. -/
namespace DirectedFlowCutGap.CompactCheckedPrefix
open BinaryArithmetic (Bits value)
open CompactPrefixCost (First)
open CompactFreshBits (Report)
open PhysicalCoverAccess (Read)
open CompactFairWord (coin)
open ChargedSourceAssembly (parseBudget parsePolynomial parsePolynomial_eval)
open Polynomial

def addFee (fee : ℕ) (r : Report) : Report :=
  ⟨r.tape,r.frame,fee+r.work+8⟩

def check {M : Type → Type} [Monad M] {A : Type} (input : Read A)
    (go : Unit → M Report) : M Report :=
  match input.1 with
  | none => pure ⟨[],none,input.2+4⟩
  | some _ => addFee input.2 <$> go ()

def vertex {M : Type → Type} [Monad M] (bit : M Bool) (s k : Bits) : M Report :=
  check (ChargedSourceAssembly.vertex s) fun _ => CompactPrefixLoop.vertex bit s k

def edge {M : Type → Type} [Monad M] (bit : M Bool) (s k : Bits) : M Report :=
  check (ChargedSourceAssembly.edge s) fun _ => CompactPrefixLoop.edge bit s k

theorem reject {M : Type → Type} [Monad M] (bit : M Bool) (s k : Bits) :
    (EncodedVertexInput.parse s = none →
      vertex bit s k = pure ⟨[],none,(ChargedSourceAssembly.vertex s).2+4⟩) ∧
    (EncodedEdgeInput.parse s = none →
      edge bit s k = pure ⟨[],none,(ChargedSourceAssembly.edge s).2+4⟩) := by
  constructor <;> intro fail
  · simp only [vertex,check,ChargedSourceAssembly.vertex_value,fail]
  · simp only [edge,check,ChargedSourceAssembly.edge_value,fail]

theorem accept (s k : Bits) :
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n), EncodedVertexInput.parse s = some ⟨n,D⟩ →
      vertex coin s k = (CompactPrefixLoop.vertex coin s k).map
        (addFee (ChargedSourceAssembly.vertex s).2)) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n), EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      edge coin s k = (CompactPrefixLoop.edge coin s k).map
        (addFee (ChargedSourceAssembly.edge s).2)) := by
  constructor <;> intro n D ok
  · simp only [vertex,check,ChargedSourceAssembly.vertex_value,ok]; rfl
  · simp only [edge,check,ChargedSourceAssembly.edge_value,ok]; rfl

private theorem price {A : Type} (p : Polynomial ℕ) (s k : Bits)
    (input : Read A) (bound : input.2 ≤ parseBudget s.length)
    (go : Unit → PMF Report)
    (ok : ∀ a, input.1 = some a → ∀ r ∈ (go ()).support,
      r.work ≤ p.eval (s.length+k.length+value k))
    (r : Report) (mem : r ∈ (check input go).support) :
    r.work ≤ (parsePolynomial + p + 8).eval (s.length+k.length+value k) := by
  have h : input.2 ≤ parsePolynomial.eval (s.length+k.length+value k) := by
    rw [← parsePolynomial_eval] at bound
    exact bound.trans (PhysicalIntegerRoundingCost.eval_mono _ (by omega))
  simp only [eval_add,eval_ofNat]
  cases parsed : input.1 with
  | none =>
    simp only [check,parsed] at mem
    change r ∈ (PMF.pure _).support at mem
    rw [PMF.support_pure,Set.mem_singleton_iff] at mem
    subst r
    dsimp only
    omega
  | some a =>
    simp only [check,parsed] at mem
    change r ∈ ((go ()).map _).support at mem
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
    exact Nat.add_le_add_right (Nat.add_le_add h (ok a parsed x hx)) 8

theorem all_inputs : ∃ p : Polynomial ℕ, ∀ s k : Bits,
    (∀ r ∈ (vertex coin s k).support, r.work ≤ p.eval (s.length+k.length+value k)) ∧
    (∀ r ∈ (edge coin s k).support, r.work ≤ p.eval (s.length+k.length+value k)) := by
  obtain ⟨p,hp⟩ := CompactPrefixBudget.paired
  refine ⟨parsePolynomial + p + 8,fun s k => ?_⟩
  constructor
  · refine price p s k _ (ChargedSourceAssembly.vertex_paid s)
      (fun _ => CompactPrefixLoop.vertex coin s k) ?_
    rintro ⟨n,D⟩ eq r mem
    exact ((hp s k).1 D ((ChargedSourceAssembly.vertex_value s).symm.trans eq) r mem).2.2
  · refine price p s k _ (ChargedSourceAssembly.edge_paid s)
      (fun _ => CompactPrefixLoop.edge coin s k) ?_
    rintro ⟨n,D⟩ eq r mem
    exact ((hp s k).2 D ((ChargedSourceAssembly.edge_value s).symm.trans eq) r mem).2.2

end DirectedFlowCutGap.CompactCheckedPrefix
