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

private def runWith (checker : ∀ n, EncodedEdgeInput.Input n → Packet n → Bits → Bits → Bool × Nat)
    (graph certificate : Bits) : Option Outcome × Nat :=
  let decoded := parseGraph graph
  match decoded.1 with
  | none => (none,decoded.2)
  | some ⟨n,D⟩ =>
    let parsed := parseAssemblyRecorded (n := n) certificate
    (parsed.1.map fun (p,suffix) => (p.factor,checker n D p graph suffix,suffix),decoded.2+parsed.2)

def run (graph certificate : Bits) : Option Outcome × Nat := runWith (fun _ => verify) graph certificate

theorem run_refines (graph certificate : Bits) :
    (run graph certificate).1 = (runPhysicalDistances graph certificate).1 ∧
    (run graph certificate).2 ≤ (runPhysicalDistances graph certificate).2 := by
  obtain ⟨decoded,paid⟩ := parseGraph_refines graph
  unfold run runWith runPhysicalDistances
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

private def verifyMasses {n : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits) : Bool × Nat :=
  let ready := AddressedRefutationPrices.prepare (n := n) D.costs graph
  verifyPhysicalMassesUsing D.adjacency ready p suffix

private theorem verifyMasses_refines {n width : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits)
    (fits : ∀ i : Fin p.upper.length, BinaryRational.StoredBounded (p.upper.get i).2 width) :
    (verifyMasses D p graph suffix).1 = (verify D p graph suffix).1 ∧
    (verifyMasses D p graph suffix).2 ≤ (verify D p graph suffix).2+physicalMassBudget n p.upper.length width :=
  verifyPhysicalMassesUsing_refines D.adjacency (AddressedRefutationPrices.prepare D.costs graph) p suffix fits

def runPhysicalMasses (graph certificate : Bits) : Option Outcome × Nat :=
  runWith (fun _ => verifyMasses) graph certificate

theorem runPhysicalMasses_refines (graph certificate : Bits) :
    observed (runPhysicalMasses graph certificate) = observed (run graph certificate) := by
  cases decoded : (parseGraph graph).1 with
  | none => simp only [runPhysicalMasses,run,runWith,decoded,observed,Option.map_none]
  | some frame =>
    obtain ⟨n,D⟩ := frame
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp only [runPhysicalMasses,run,runWith,decoded,parsed,observed,Option.map_none]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      have prior : LeastFactorCertificateWire.parse certificate = some (p,suffix) :=
        (LeastFactorCertificateWire.parseTreeRecorded_value certificate).symm.trans
          ((LeastFactorCertificateWire.parseAssemblyRecorded_value certificate).symm.trans parsed)
      have fits := (LeastFactorCertificateWire.parsed_fields prior).2.2.1
      simp only [runPhysicalMasses,run,runWith,decoded,parsed,observed,Option.map_some,
        (verifyMasses_refines D p graph suffix fits).1]

private theorem massBudget_eval (n s width : Polynomial Nat) (span : Nat) :
    (physicalMassBudget n s width).eval span = physicalMassBudget (n.eval span) (s.eval span) (width.eval span) := by
  simp [physicalMassBudget,AddressedFractionFieldCache.prepBudget,AddressedFractionFieldCache.lookupBudget,
    PhysicalCertificateMaskReads.wordCachePrepBudget,PhysicalCertificateMaskReads.wordCacheLookupBudget,
    PhysicalCertificateMaskReads.cacheCost,AddressedVectorSetup.heapBudget,AddressedVectorSetup.packBudget,
    AddressedVectorRead.keyBudget,AddressedVectorRead.budget_eval]

private theorem massBudget_mono {n d s count width limit : Nat}
    (dims : n ≤ d) (slots : s ≤ count) (bits : width ≤ limit) :
    physicalMassBudget n s width ≤ physicalMassBudget d count limit := by
  unfold physicalMassBudget AddressedFractionFieldCache.prepBudget AddressedFractionFieldCache.lookupBudget
    PhysicalCertificateMaskReads.wordCachePrepBudget PhysicalCertificateMaskReads.wordCacheLookupBudget
    PhysicalCertificateMaskReads.cacheCost AddressedVectorSetup.heapBudget AddressedVectorSetup.packBudget
    AddressedVectorRead.keyBudget AddressedVectorRead.budget
  dsimp only [AddressedVectorSetup.heapBudget,AddressedVectorRead.keyBudget]
  gcongr

noncomputable def massPolynomial : Polynomial Nat := physicalMassBudget Polynomial.X Polynomial.X Polynomial.X

theorem runPhysicalMasses_polynomial (graph certificate : Bits) :
    recordedFee (runPhysicalMasses graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + physicalUpperPolynomial +
        physicalPricePolynomial + physicalMaskPolynomial + physicalWeightPolynomial + physicalDistancePolynomial +
        massPolynomial).eval (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add]
  simp only [massPolynomial,massBudget_eval,Polynomial.eval_X]
  have baseline := run_polynomial graph certificate
  have added : recordedFee (runPhysicalMasses graph certificate) ≤
      recordedFee (run graph certificate) +
        physicalMassBudget (graph.length+certificate.length+1) (graph.length+certificate.length+1)
          (graph.length+certificate.length+1) := by
    cases decoded : (parseGraph graph).1 with
    | none => simp only [runPhysicalMasses,run,runWith,decoded,recordedFee,Option.map_none,Option.getD_none]
              exact Nat.le_add_right _ _
    | some frame =>
      obtain ⟨n,D⟩ := frame
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp only [runPhysicalMasses,run,runWith,decoded,parsed,recordedFee,Option.map_none,Option.getD_none]
                exact Nat.le_add_right _ _
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have graphOld : MeasuredRescaleWire.unpack graph =
            some ⟨n,D.adjacency,PhysicalWeakCutWire.weights D⟩ := by
          rw [← MeasuredRescaleWire.unpackPaid_value, ← (parseGraph_refines graph).1, decoded]
          rfl
        have certOld : LeastFactorCertificateWire.parse certificate = some (p,suffix) :=
          (LeastFactorCertificateWire.parseTreeRecorded_value certificate).symm.trans
            ((LeastFactorCertificateWire.parseAssemblyRecorded_value certificate).symm.trans parsed)
        have vertices := (MeasuredRescaleWire.unpack_fields graphOld).1
        obtain ⟨_,slots,fits,_⟩ := LeastFactorCertificateWire.parsed_fields certOld
        have paid := (verifyMasses_refines D p graph suffix fits).2
        have budget := massBudget_mono (n := n) (s := p.upper.length) (width := certificate.length)
          (d := graph.length+certificate.length+1) (count := graph.length+certificate.length+1)
          (limit := graph.length+certificate.length+1) (by omega) (by omega) (by omega)
        simp only [runPhysicalMasses,run,runWith,decoded,parsed,recordedFee,Option.map_some,Option.getD_some]
        omega
  exact added.trans (Nat.add_le_add_right baseline _)

private def verifyGraph {n : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits) : Bool × Nat :=
  let ready := AddressedRefutationPrices.prepare (n := n) D.costs graph
  verifyPhysicalGraphUsing D.adjacency ready p graph suffix

private theorem verifyGraph_refines {n : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits) :
    (verifyGraph D p graph suffix).1 = (verifyMasses D p graph suffix).1 ∧
    (verifyGraph D p graph suffix).2 ≤ (verifyMasses D p graph suffix).2+physicalGraphBudget n :=
  verifyPhysicalGraphUsing_refines D.adjacency (AddressedRefutationPrices.prepare D.costs graph) p graph suffix

def runPhysicalGraph (graph certificate : Bits) : Option Outcome × Nat :=
  runWith (fun _ => verifyGraph) graph certificate

theorem runPhysicalGraph_refines (graph certificate : Bits) :
    observed (runPhysicalGraph graph certificate) = observed (runPhysicalMasses graph certificate) := by
  cases decoded : (parseGraph graph).1 with
  | none => simp only [runPhysicalGraph,runPhysicalMasses,runWith,decoded,observed,Option.map_none]
  | some frame =>
    obtain ⟨n,D⟩ := frame
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp only [runPhysicalGraph,runPhysicalMasses,runWith,decoded,parsed,observed,Option.map_none]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      simp only [runPhysicalGraph,runPhysicalMasses,runWith,decoded,parsed,observed,Option.map_some,
        (verifyGraph_refines D p graph suffix).1]

noncomputable def graphPolynomial : Polynomial Nat := physicalGraphBudget Polynomial.X

theorem runPhysicalGraph_polynomial (graph certificate : Bits) :
    recordedFee (runPhysicalGraph graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + physicalUpperPolynomial +
        physicalPricePolynomial + physicalMaskPolynomial + physicalWeightPolynomial + physicalDistancePolynomial +
        massPolynomial + graphPolynomial).eval (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add]
  simp only [graphPolynomial,physicalGraphBudget_eval,Polynomial.eval_X]
  have baseline := runPhysicalMasses_polynomial graph certificate
  have added : recordedFee (runPhysicalGraph graph certificate) ≤
      recordedFee (runPhysicalMasses graph certificate) +
        physicalGraphBudget (graph.length+certificate.length+1) := by
    cases decoded : (parseGraph graph).1 with
    | none => simp only [runPhysicalGraph,runPhysicalMasses,runWith,decoded,recordedFee,
                Option.map_none,Option.getD_none]
              exact Nat.le_add_right _ _
    | some frame =>
      obtain ⟨n,D⟩ := frame
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp only [runPhysicalGraph,runPhysicalMasses,runWith,decoded,parsed,recordedFee,
                  Option.map_none,Option.getD_none]
                exact Nat.le_add_right _ _
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have graphOld : MeasuredRescaleWire.unpack graph =
            some ⟨n,D.adjacency,PhysicalWeakCutWire.weights D⟩ := by
          rw [← MeasuredRescaleWire.unpackPaid_value, ← (parseGraph_refines graph).1, decoded]
          rfl
        have vertices := (MeasuredRescaleWire.unpack_fields graphOld).1
        have paid := (verifyGraph_refines D p graph suffix).2
        have budget := physicalGraphBudget_mono (n := n) (cap := graph.length+certificate.length+1) (by omega)
        simp only [runPhysicalGraph,runPhysicalMasses,runWith,decoded,parsed,recordedFee,
          Option.map_some,Option.getD_some]
        omega
  exact added.trans (Nat.add_le_add_right baseline _)

private def verifySharedGraph {n : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits) : Bool × Nat :=
  let ready := AddressedRefutationPrices.prepare (n := n) D.costs graph
  verifySharedGraphUsing D.adjacency ready p suffix

private theorem verifySharedGraph_refines {n : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits) :
    (verifySharedGraph D p graph suffix).1 = (verifyMasses D p graph suffix).1 ∧
    (verifySharedGraph D p graph suffix).2 ≤ (verifyMasses D p graph suffix).2+sharedGraphBudget n :=
  verifySharedGraphUsing_refines D.adjacency (AddressedRefutationPrices.prepare D.costs graph) p suffix

def runSharedGraph (graph certificate : Bits) : Option Outcome × Nat :=
  runWith (fun _ => verifySharedGraph) graph certificate

theorem runSharedGraph_refines (graph certificate : Bits) :
    observed (runSharedGraph graph certificate) = observed (runPhysicalMasses graph certificate) := by
  cases decoded : (parseGraph graph).1 with
  | none => simp only [runSharedGraph,runPhysicalMasses,runWith,decoded,observed,Option.map_none]
  | some frame =>
    obtain ⟨n,D⟩ := frame
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp only [runSharedGraph,runPhysicalMasses,runWith,decoded,parsed,observed,Option.map_none]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      simp only [runSharedGraph,runPhysicalMasses,runWith,decoded,parsed,observed,Option.map_some,
        (verifySharedGraph_refines D p graph suffix).1]

noncomputable def sharedGraphPolynomial : Polynomial Nat := sharedGraphBudget Polynomial.X

theorem runSharedGraph_polynomial (graph certificate : Bits) :
    recordedFee (runSharedGraph graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + physicalUpperPolynomial +
        physicalPricePolynomial + physicalMaskPolynomial + physicalWeightPolynomial + physicalDistancePolynomial +
        massPolynomial + sharedGraphPolynomial).eval (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add]
  simp only [sharedGraphPolynomial,sharedGraphBudget_eval,Polynomial.eval_X]
  have baseline := runPhysicalMasses_polynomial graph certificate
  have added : recordedFee (runSharedGraph graph certificate) ≤
      recordedFee (runPhysicalMasses graph certificate) +
        sharedGraphBudget (graph.length+certificate.length+1) := by
    cases decoded : (parseGraph graph).1 with
    | none => simp only [runSharedGraph,runPhysicalMasses,runWith,decoded,recordedFee,
                Option.map_none,Option.getD_none]
              exact Nat.le_add_right _ _
    | some frame =>
      obtain ⟨n,D⟩ := frame
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp only [runSharedGraph,runPhysicalMasses,runWith,decoded,parsed,recordedFee,
                  Option.map_none,Option.getD_none]
                exact Nat.le_add_right _ _
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have graphOld : MeasuredRescaleWire.unpack graph =
            some ⟨n,D.adjacency,PhysicalWeakCutWire.weights D⟩ := by
          rw [← MeasuredRescaleWire.unpackPaid_value, ← (parseGraph_refines graph).1, decoded]
          rfl
        have vertices := (MeasuredRescaleWire.unpack_fields graphOld).1
        have paid := (verifySharedGraph_refines D p graph suffix).2
        have budget := sharedGraphBudget_mono (n := n) (cap := graph.length+certificate.length+1) (by omega)
        simp only [runSharedGraph,runPhysicalMasses,runWith,decoded,parsed,recordedFee,
          Option.map_some,Option.getD_some]
        omega
  exact added.trans (Nat.add_le_add_right baseline _)

private def verifyCachedUpper {n : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits) : Bool × Nat :=
  let ready := AddressedRefutationPrices.prepare (n := n) D.costs graph
  verifyCachedUpperUsing D.adjacency ready p suffix

private theorem verifyCachedUpper_refines {n : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits) :
    (verifyCachedUpper D p graph suffix).1 = (verifySharedGraph D p graph suffix).1 ∧
    (verifyCachedUpper D p graph suffix).2 ≤
      (verifySharedGraph D p graph suffix).2+cachedUpperCost n p.upper.length :=
  verifyCachedUpperUsing_refines D.adjacency (AddressedRefutationPrices.prepare D.costs graph) p suffix

def runCachedUpper (graph certificate : Bits) : Option Outcome × Nat :=
  runWith (fun _ => verifyCachedUpper) graph certificate

theorem runCachedUpper_refines (graph certificate : Bits) :
    observed (runCachedUpper graph certificate) = observed (runSharedGraph graph certificate) := by
  cases decoded : (parseGraph graph).1 with
  | none => simp only [runCachedUpper,runSharedGraph,runWith,decoded,observed,Option.map_none]
  | some frame =>
    obtain ⟨n,D⟩ := frame
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp only [runCachedUpper,runSharedGraph,runWith,decoded,parsed,observed,Option.map_none]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      simp only [runCachedUpper,runSharedGraph,runWith,decoded,parsed,observed,Option.map_some,
        (verifyCachedUpper_refines D p graph suffix).1]

noncomputable def cachedUpperPolynomial : Polynomial Nat := cachedUpperCost Polynomial.X Polynomial.X

theorem runCachedUpper_polynomial (graph certificate : Bits) :
    recordedFee (runCachedUpper graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + physicalUpperPolynomial +
        physicalPricePolynomial + physicalMaskPolynomial + physicalWeightPolynomial + physicalDistancePolynomial +
        massPolynomial + sharedGraphPolynomial + cachedUpperPolynomial).eval (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add]
  simp only [cachedUpperPolynomial,cachedUpperCost_eval,Polynomial.eval_X]
  have baseline := runSharedGraph_polynomial graph certificate
  have added : recordedFee (runCachedUpper graph certificate) ≤
      recordedFee (runSharedGraph graph certificate) +
        cachedUpperCost (graph.length+certificate.length+1) (graph.length+certificate.length+1) := by
    cases decoded : (parseGraph graph).1 with
    | none => simp only [runCachedUpper,runSharedGraph,runWith,decoded,recordedFee,Option.map_none,Option.getD_none]
              exact Nat.le_add_right _ _
    | some frame =>
      obtain ⟨n,D⟩ := frame
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp only [runCachedUpper,runSharedGraph,runWith,decoded,parsed,recordedFee,Option.map_none,Option.getD_none]
                exact Nat.le_add_right _ _
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have graphOld : MeasuredRescaleWire.unpack graph =
            some ⟨n,D.adjacency,PhysicalWeakCutWire.weights D⟩ := by
          rw [← MeasuredRescaleWire.unpackPaid_value, ← (parseGraph_refines graph).1, decoded]
          rfl
        have certOld : LeastFactorCertificateWire.parse certificate = some (p,suffix) :=
          (LeastFactorCertificateWire.parseTreeRecorded_value certificate).symm.trans
            ((LeastFactorCertificateWire.parseAssemblyRecorded_value certificate).symm.trans parsed)
        have vertices := (MeasuredRescaleWire.unpack_fields graphOld).1
        have supports := (LeastFactorCertificateWire.parsed_fields certOld).2.1
        have paid := (verifyCachedUpper_refines D p graph suffix).2
        have budget := cachedUpperCost_mono (n := n) (supports := p.upper.length)
          (dim := graph.length+certificate.length+1) (limit := graph.length+certificate.length+1)
          (by omega) (by omega)
        simp only [runCachedUpper,runSharedGraph,runWith,decoded,parsed,recordedFee,Option.map_some,Option.getD_some]
        omega
  exact added.trans (Nat.add_le_add_right baseline _)

private def verifyCachedBoth {n : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits) : Bool × Nat :=
  let ready := AddressedRefutationPrices.prepare (n := n) D.costs graph
  verifyCachedBothUsing D.adjacency ready p suffix

private theorem verifyCachedBoth_refines {n : Nat} (D : EncodedEdgeInput.Input n) (p : Packet n) (graph suffix : Bits) :
    (verifyCachedBoth D p graph suffix).1 = (verifyCachedUpper D p graph suffix).1 ∧
    (verifyCachedBoth D p graph suffix).2 ≤
      (verifyCachedUpper D p graph suffix).2+cachedPredecessorBudget n (MeasuredFactorRefutation.nodeCount p.tree) :=
  verifyCachedBothUsing_refines D.adjacency (AddressedRefutationPrices.prepare D.costs graph) p suffix

def runCachedBoth (graph certificate : Bits) : Option Outcome × Nat :=
  runWith (fun _ => verifyCachedBoth) graph certificate

theorem runCachedBoth_refines (graph certificate : Bits) :
    observed (runCachedBoth graph certificate) = observed (runCachedUpper graph certificate) := by
  cases decoded : (parseGraph graph).1 with
  | none => simp only [runCachedBoth,runCachedUpper,runWith,decoded,observed,Option.map_none]
  | some frame =>
    obtain ⟨n,D⟩ := frame
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp only [runCachedBoth,runCachedUpper,runWith,decoded,parsed,observed,Option.map_none]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      simp only [runCachedBoth,runCachedUpper,runWith,decoded,parsed,observed,Option.map_some,
        (verifyCachedBoth_refines D p graph suffix).1]

noncomputable def cachedBothPolynomial : Polynomial Nat := cachedPredecessorBudget Polynomial.X Polynomial.X

theorem runCachedBoth_polynomial (graph certificate : Bits) :
    recordedFee (runCachedBoth graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + physicalUpperPolynomial +
        physicalPricePolynomial + physicalMaskPolynomial + physicalWeightPolynomial + physicalDistancePolynomial +
        massPolynomial + sharedGraphPolynomial + cachedUpperPolynomial + cachedBothPolynomial).eval (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add]
  simp only [cachedBothPolynomial,cachedPredecessorBudget_eval,Polynomial.eval_X]
  have baseline := runCachedUpper_polynomial graph certificate
  have added : recordedFee (runCachedBoth graph certificate) ≤
      recordedFee (runCachedUpper graph certificate) +
        cachedPredecessorBudget (graph.length+certificate.length+1) (graph.length+certificate.length+1) := by
    cases decoded : (parseGraph graph).1 with
    | none => simp only [runCachedBoth,runCachedUpper,runWith,decoded,recordedFee,Option.map_none,Option.getD_none]
              exact Nat.le_add_right _ _
    | some frame =>
      obtain ⟨n,D⟩ := frame
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp only [runCachedBoth,runCachedUpper,runWith,decoded,parsed,recordedFee,Option.map_none,Option.getD_none]
                exact Nat.le_add_right _ _
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have graphOld : MeasuredRescaleWire.unpack graph =
            some ⟨n,D.adjacency,PhysicalWeakCutWire.weights D⟩ := by
          rw [← MeasuredRescaleWire.unpackPaid_value, ← (parseGraph_refines graph).1, decoded]
          rfl
        have certOld : LeastFactorCertificateWire.parse certificate = some (p,suffix) :=
          (LeastFactorCertificateWire.parseTreeRecorded_value certificate).symm.trans
            ((LeastFactorCertificateWire.parseAssemblyRecorded_value certificate).symm.trans parsed)
        have vertices := (MeasuredRescaleWire.unpack_fields graphOld).1
        have nodes := LeastFactorCertificateWire.parse_tree_nodes certOld
        have paid := (verifyCachedBoth_refines D p graph suffix).2
        have budget := cachedPredecessorBudget_mono (n := n) (nodes := MeasuredFactorRefutation.nodeCount p.tree)
          (dim := graph.length+certificate.length+1) (limit := graph.length+certificate.length+1)
          (by omega) (by omega)
        simp only [runCachedBoth,runCachedUpper,runWith,decoded,parsed,recordedFee,Option.map_some,Option.getD_some]
        omega
  exact added.trans (Nat.add_le_add_right baseline _)

end DirectedFlowCutGap.FlatCertificateGraphWire
