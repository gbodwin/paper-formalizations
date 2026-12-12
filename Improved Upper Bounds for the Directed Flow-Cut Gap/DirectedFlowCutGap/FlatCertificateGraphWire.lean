import DirectedFlowCutGap.PackedUpperCertificateWire
import DirectedFlowCutGap.PhysicalWeakCutWire

/-! The original parsed flat vector is already in the order required by the
physical weight cache. Install it directly and leave the typed matrix to the
refinement proof. -/
namespace DirectedFlowCutGap.FlatCertificateGraphWire

open BinaryArithmetic (Bits)
open LeastFactorCertificateWire (Packet Outcome parseAssemblyRecorded)
open LeastCertificatePolynomialBound (budgetPolynomial recordedFee)
open PackedUpperCertificateWire

private def parseGraph (graph : Bits) : Option (Σ n, EncodedEdgeInput.Input n) × Nat :=
  let original := ChargedSourceAssembly.edge graph
  match original.1 with
  | none => (none,original.2+3)
  | some frame =>
    if frame.2.demands.isEmpty then (some frame,original.2+5)
    else (none,original.2+5)

private def projected (frame : Σ n, EncodedEdgeInput.Input n) :
    Σ n, BinaryFractionalWalkOracle.Adjacency n × RationalEdgeThresholds.Weights n :=
  ⟨frame.1,frame.2.adjacency,PhysicalWeakCutWire.weights frame.2⟩

private theorem parseGraph_refines (graph : Bits) :
    (parseGraph graph).1.map projected = (MeasuredRescaleWire.unpackPaid graph).1 ∧
      (parseGraph graph).2 ≤ (MeasuredRescaleWire.unpackPaid graph).2 := by
  unfold parseGraph MeasuredRescaleWire.unpackPaid
  dsimp only
  cases raw : (ChargedSourceAssembly.edge graph).1 with
  | none => exact ⟨rfl,Nat.le_refl _⟩
  | some frame =>
    obtain ⟨n,D⟩ := frame
    dsimp only
    split
    · constructor
      · rfl
      · apply Nat.add_le_add_left
        change 5 ≤ 20*n*n+12*n+8
        omega
    · exact ⟨rfl,Nat.le_refl _⟩

private theorem weights_flatten {n : Nat} (frame : EncodedEdgeInput.Input n) :
    (PhysicalWeakCutWire.weights frame).flatten = frame.costs := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_flatten]
  simp only [PhysicalWeakCutWire.weights,Vector.getElem_ofFn]
  have coordinate : (⟨i / n,by
        rwa [Nat.div_lt_iff_lt_mul (Nat.pos_of_lt_mul_left hi)]⟩,
      ⟨i % n,Nat.mod_lt _ (Nat.pos_of_lt_mul_left hi)⟩) = finProdFinEquiv.symm ⟨i,hi⟩ := rfl
  exact congrArg frame.costs.get ((congrArg finProdFinEquiv coordinate).trans
    (Equiv.apply_symm_apply finProdFinEquiv ⟨i,hi⟩))

def verify {n : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits) : Bool × Nat :=
  let ready := AddressedRefutationPrices.prepare (n := n) D.costs graph
  verifyPhysicalDistancesUsing D.adjacency ready p suffix

theorem verify_eq {n : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits) :
    verify D p graph suffix = verifyPhysicalDistances D.adjacency (PhysicalWeakCutWire.weights D) p graph suffix := by
  unfold verify verifyPhysicalDistances
  rw [AddressedCertificateWeights.prepare_flat,weights_flatten]

def run (graph certificate : Bits) : Option Outcome × Nat :=
  let decoded := parseGraph graph
  match decoded.1 with
  | none => (none,decoded.2)
  | some ⟨n,D⟩ =>
    let parsed := parseAssemblyRecorded (n := n) certificate
    (parsed.1.map fun (p,suffix) => (p.factor,verify D p graph suffix,suffix),decoded.2+parsed.2)

theorem run_refines (graph certificate : Bits) :
    (run graph certificate).1 = (runPhysicalDistances graph certificate).1 ∧
    (run graph certificate).2 ≤ (runPhysicalDistances graph certificate).2 := by
  obtain ⟨decoded,paid⟩ := parseGraph_refines graph
  unfold run runPhysicalDistances
  dsimp only
  rw [← decoded]
  cases raw : (parseGraph graph).1 with
  | none =>
    simp only [Option.map_none]
    exact ⟨True.intro,paid⟩
  | some frame =>
    obtain ⟨n,D⟩ := frame
    simp only [Option.map_some,projected,verify_eq]
    exact ⟨True.intro,Nat.add_le_add_right paid _⟩


theorem run_polynomial (graph certificate : Bits) :
    recordedFee (run graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + physicalUpperPolynomial +
        physicalPricePolynomial + physicalMaskPolynomial + physicalWeightPolynomial + physicalDistancePolynomial).eval
          (graph.length+certificate.length+1) := by
  have same := run_refines graph certificate
  have work : recordedFee (run graph certificate) ≤ recordedFee (runPhysicalDistances graph certificate) := by
    unfold recordedFee
    rw [same.1]
    exact Nat.add_le_add_right same.2 _
  exact work.trans (runPhysicalDistances_polynomial graph certificate)

end DirectedFlowCutGap.FlatCertificateGraphWire
