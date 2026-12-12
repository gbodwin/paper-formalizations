import DirectedFlowCutGap.ReducedPriceCertificate

/-! A density-independent case at the original total. Symmetry is required
only for actual arcs, and the return condition only at the tested threshold. -/
namespace DirectedFlowCutGap.BidirectedPriceGuarantee

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open ShortFamilyOriginalFactor (factor)
open ShortListTrial (ban)
open ShortFamilyBenchmark (target)
open JointShortList (Law Valid)
open ReducedPriceCertificate (inspect of_returns sound of_crossings banned)
open ForbiddenCrossings (crossing classes Returns)
open MeasuredRescaleWire (unpack)
variable {n : ℕ}

def Symmetric (A : Adjacency n) (w : Weights n) : Prop :=
  ∀ s t, (graph A).Adj s t →
    (graph A).Adj t s ∧ originalWeight A w (t,s) = originalWeight A w (s,t)

theorem returns {A : Adjacency n} {w : Weights n} (sym : Symmetric A w) (T a : ℕ) :
    Returns A (ban (target A w a) T) := by
  intro s t arc
  obtain ⟨adj,eq⟩ := sym s t arc.1
  have h := (Finset.mem_filter.mp arc.2).2
  have back : (t,s) ∈ ban (target A w a) T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [target,eq]
    exact h
  exact ⟨.cons ⟨adj,back⟩ (.refl _)⟩

theorem symmetric (pos : 0 < n) {A : Adjacency n} {w : Weights n} (sym : Symmetric A w) :
    Valid A w (JointShortList.run A w) ∧ (inspect A w).accepted = true ∧
    Law A w (8*(factor A w : ℝ)) := by
  have yes := of_returns pos (A:=A) (w:=w)
    (returns sym (2*n) (ReducedPriceCertificate.predecessor A w))
  exact ⟨(JointShortList.both pos A w).1,yes,sound pos yes⟩

theorem symmetric_fair {source : BinaryArithmetic.Bits} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,A,w⟩) (sym : Symmetric A w) (e : Edge n) :
    BinaryJointDraw.deletion source e ≤ 16*(factor A w : ℝ)*(originalWeight A w e : ℝ) :=
  ReducedPriceCertificate.fair parsed (symmetric e.1.pos sym).2.1 e

theorem miss_crossings (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (miss : (inspect A w).accepted = false) :
    2 * classes A (banned A w) < (crossing A (banned A w)).card := by
  apply lt_of_not_ge
  intro few
  have yes := of_crossings pos (A:=A) (w:=w) few
  rw [miss] at yes
  contradiction

end DirectedFlowCutGap.BidirectedPriceGuarantee
