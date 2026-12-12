import DirectedFlowCutGap.AddressedGraphRelaxation
import DirectedFlowCutGap.AddressedFractionFieldCache
import DirectedFlowCutGap.AddressedCertificateDistances
import DirectedFlowCutGap.AddressedCertificateWeights
import DirectedFlowCutGap.AddressedRefutationPrices
import DirectedFlowCutGap.LeastCertificatePolynomialBound

/-! Use direct reads for the upper masks of the supplied certificate. -/
namespace DirectedFlowCutGap.PackedUpperCertificateWire

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire (Packet Outcome parseAssemblyRecorded)
open LeastCertificatePolynomialBound (recordedFee budgetPolynomial)
open MeasuredUpperCertificateGuard (checkPacked extraMaskBudget)

private def finish (upper : Bool × Nat) (factor : Nat) (lower : Unit → Bool × Nat) : Bool × Nat :=
  if upper.1 then
    if factor = 0 then (true,upper.2+4)
    else
      let below := lower ()
      (below.1,upper.2+below.2+4)
  else (false,upper.2+4)

private theorem finish_refines {new old : Bool × Nat} {k extra : Nat} (lower : Unit → Bool × Nat)
    (value : new.1 = old.1) (paid : new.2 ≤ old.2+extra) :
    (finish new k lower).1 = (finish old k lower).1 ∧
      (finish new k lower).2 ≤ (finish old k lower).2+extra := by
  simp only [finish,value]
  split
  · split <;> dsimp only <;> constructor <;> first | rfl | omega
  · dsimp only
    exact ⟨rfl, by omega⟩

def verify {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) : Bool × Nat :=
  let upper := checkPacked A w p.factor (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2)
  finish upper p.factor fun _ =>
    MeasuredFactorRefutation.check A w (p.factor-1)
      (fun e => p.prices[(finProdFinEquiv e).val]) p.tree

theorem verify_refines {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) :
    (verify A w p).1 = (LeastFactorCertificateWire.verify A w p).1 ∧
      (verify A w p).2 ≤ (LeastFactorCertificateWire.verify A w p).2 + extraMaskBudget n p.upper.length := by
  let masks := fun i : Fin p.upper.length => (p.upper.get i).1
  let mass := fun i : Fin p.upper.length => (p.upper.get i).2
  let packed := checkPacked A w p.factor masks mass
  let original := MeasuredUpperCertificateGuard.check A w p.factor
    (fun i => LeastFactorCertificateWire.cutOfMask (masks i)) mass
  have value : packed.1 = original.1 := MeasuredUpperCertificateGuard.checkPacked_value A w p.factor masks mass
  have paid : packed.2 ≤ original.2 + extraMaskBudget n p.upper.length :=
    MeasuredUpperCertificateGuard.checkPacked_paid A w p.factor masks mass
  exact finish_refines (k := p.factor)
    (fun _ => MeasuredFactorRefutation.check A w (p.factor-1)
      (fun e => p.prices[(finProdFinEquiv e).val]) p.tree) value paid

theorem verify_sound {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n)
    (accepted : (verify A w p).1 = true) :
    RationalInstanceEdgeFactor.least A w = p.factor :=
  LeastFactorCertificateWire.verify_sound A w p ((verify_refines A w p).1 ▸ accepted)

def run (graph certificate : Bits) : Option Outcome × Nat :=
  let decoded := MeasuredRescaleWire.unpackPaid graph
  match decoded.1 with
  | none => (none,decoded.2)
  | some ⟨n,A,w⟩ =>
    let parsed := parseAssemblyRecorded (n := n) certificate
    (parsed.1.map fun (p,suffix) => (p.factor,verify A w p,suffix),decoded.2+parsed.2)

/-- Ignore the two fee counters and retain the actual checker outcome and suffix. -/
def observed (result : Option Outcome × Nat) : Option (Nat × Bool × Bits) :=
  result.1.map fun (level,(accepted,_),suffix) => (level,accepted,suffix)

theorem run_refines (graph certificate : Bits) :
    observed (run graph certificate) =
      observed (LeastFactorCertificateWire.runAssemblyRecorded graph certificate) := by
  cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
  | none => simp [run,LeastFactorCertificateWire.runAssemblyRecorded,observed,decoded]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp [run,LeastFactorCertificateWire.runAssemblyRecorded,observed,decoded,parsed]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      simp [run,LeastFactorCertificateWire.runAssemblyRecorded,observed,decoded,parsed,(verify_refines A w p).1]

open Polynomial (X)

noncomputable def maskPolynomial : Polynomial Nat :=
  X*MeasuredDirectDemandMask.tableBudget X 7+X*X*(7*X)

private theorem extra_le_eval {n s span : Nat} (nFits : n ≤ span) (sFits : s ≤ span) :
    extraMaskBudget n s ≤ maskPolynomial.eval span := by
  simp [maskPolynomial,extraMaskBudget,MeasuredDirectDemandMask.tableBudget,
    BinaryArrayBatch.childCeiling]
  gcongr

theorem run_polynomial (graph certificate : Bits) :
    recordedFee (run graph certificate) ≤
      (budgetPolynomial + maskPolynomial).eval (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add]
  have base := LeastCertificatePolynomialBound.recorded_polynomial_all graph certificate
  have comparison : recordedFee (run graph certificate) ≤
      recordedFee (LeastFactorCertificateWire.runAssemblyRecorded graph certificate) +
        maskPolynomial.eval (graph.length+certificate.length+1) := by
    cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
    | none => simp [run,LeastFactorCertificateWire.runAssemblyRecorded,decoded,recordedFee]
    | some data =>
      obtain ⟨n,A,w⟩ := data
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp [run,LeastFactorCertificateWire.runAssemblyRecorded,decoded,parsed,recordedFee]
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have decoded' : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩ :=
          (MeasuredRescaleWire.unpackPaid_value graph).symm.trans decoded
        have parsed' : LeastFactorCertificateWire.parse certificate = some (p,suffix) :=
          (LeastFactorCertificateWire.parseTreeRecorded_value certificate).symm.trans
            ((LeastFactorCertificateWire.parseAssemblyRecorded_value certificate).symm.trans parsed)
        have nFits := (MeasuredRescaleWire.unpack_fields decoded').1
        have sFits := (LeastFactorCertificateWire.parsed_fields parsed').2.1
        have extra := extra_le_eval (n := n) (s := p.upper.length) (span := graph.length+certificate.length+1) (by omega) (by omega)
        have paid := (verify_refines A w p).2
        simp only [run,LeastFactorCertificateWire.runAssemblyRecorded,decoded,parsed,recordedFee,
          Option.map_some,Option.getD_some]
        omega
  exact comparison.trans (Nat.add_le_add_right base _)


open MeasuredFactorRefutation (checkFlags nodeCount refutationMaskBudget)

/-- Read the upper masks and maintain the predecessor work as charged masks. -/
def verifyMasks {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) : Bool × Nat :=
  let upper := checkPacked A w p.factor (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2)
  finish upper p.factor fun _ =>
    checkFlags A w (p.factor-1) (fun e => p.prices[(finProdFinEquiv e).val]) p.tree

private theorem finish_lower {upper : Bool × Nat} {k extra : Nat} {new old : Unit → Bool × Nat}
    (value : (new ()).1 = (old ()).1) (paid : (new ()).2 ≤ (old ()).2 + extra) :
    (finish upper k new).1 = (finish upper k old).1 ∧
      (finish upper k new).2 ≤ (finish upper k old).2 + extra := by
  unfold finish
  split
  · split
    · exact ⟨rfl,Nat.le_add_right _ _⟩
    · dsimp only
      exact ⟨value,by omega⟩
  · exact ⟨rfl,Nat.le_add_right _ _⟩

theorem verifyMasks_refines {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) :
    (verifyMasks A w p).1 = (verify A w p).1 ∧
    (verifyMasks A w p).2 ≤ (verify A w p).2 + refutationMaskBudget n (nodeCount p.tree) := by
  have refinement := MeasuredFactorRefutation.checkFlags_refines A w (p.factor-1)
    (fun e => p.prices[(finProdFinEquiv e).val]) p.tree
  exact finish_lower refinement.1 refinement.2

theorem verifyMasks_sound {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n)
    (accepted : (verifyMasks A w p).1 = true) : RationalInstanceEdgeFactor.least A w = p.factor :=
  verify_sound A w p ((verifyMasks_refines A w p).1 ▸ accepted)

def runMasks (graph certificate : Bits) : Option Outcome × Nat :=
  let decoded := MeasuredRescaleWire.unpackPaid graph
  match decoded.1 with
  | none => (none,decoded.2)
  | some ⟨n,A,w⟩ =>
    let parsed := parseAssemblyRecorded (n := n) certificate
    (parsed.1.map fun (p,suffix) => (p.factor,verifyMasks A w p,suffix),decoded.2+parsed.2)

theorem runMasks_refines (graph certificate : Bits) :
    observed (runMasks graph certificate) = observed (run graph certificate) := by
  cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
  | none => simp [runMasks,run,observed,decoded]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp [runMasks,run,observed,decoded,parsed]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      simp [runMasks,run,observed,decoded,parsed,(verifyMasks_refines A w p).1]

noncomputable def refutationMaskPolynomial : Polynomial Nat := refutationMaskBudget X X

private theorem refutationMaskPolynomial_eval (span : Nat) :
    refutationMaskPolynomial.eval span = refutationMaskBudget span span := by
  simp [refutationMaskPolynomial,refutationMaskBudget,MeasuredFactorRefutation.refutationBranchMaskBudget,
    MeasuredFactorRefutation.maskEditBudget,MeasuredDirectDemandMask.tableBudget,
    MeasuredDirectDemandMask.comparisonCap,BinaryArrayBatch.childCeiling]

theorem runMasks_polynomial (graph certificate : Bits) :
    recordedFee (runMasks graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial).eval
        (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add,refutationMaskPolynomial_eval]
  have base := run_polynomial graph certificate
  have comparison : recordedFee (runMasks graph certificate) ≤ recordedFee (run graph certificate) +
      refutationMaskBudget (graph.length+certificate.length+1) (graph.length+certificate.length+1) := by
    cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
    | none => simp [runMasks,run,decoded,recordedFee]
    | some data =>
      obtain ⟨n,A,w⟩ := data
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp [runMasks,run,decoded,parsed,recordedFee]
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have decoded' : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩ :=
          (MeasuredRescaleWire.unpackPaid_value graph).symm.trans decoded
        have parsed' : LeastFactorCertificateWire.parse certificate = some (p,suffix) :=
          (LeastFactorCertificateWire.parseTreeRecorded_value certificate).symm.trans
            ((LeastFactorCertificateWire.parseAssemblyRecorded_value certificate).symm.trans parsed)
        have nFits := (MeasuredRescaleWire.unpack_fields decoded').1
        have nodesFit := LeastFactorCertificateWire.parse_tree_nodes parsed'
        have extra := MeasuredFactorRefutation.refutationMaskBudget_mono
          (m := graph.length+certificate.length+1) (cap := graph.length+certificate.length+1)
          (n := n) (nodes := nodeCount p.tree) (by omega) (by omega)
        have paid := (verifyMasks_refines A w p).2
        simp only [runMasks,run,decoded,parsed,recordedFee,Option.map_some,Option.getD_some]
        omega
  exact comparison.trans (Nat.add_le_add_right base _)


open MeasuredUpperCertificateGuard (checkAddressed addressedMaskBudget)

def verifyAddresses {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) : Bool × Nat :=
  let upper := checkAddressed A w p.factor (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2)
  finish upper p.factor fun _ =>
    checkFlags A w (p.factor-1) (fun e => p.prices[(finProdFinEquiv e).val]) p.tree

theorem verifyAddresses_refines {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) :
    (verifyAddresses A w p).1 = (verifyMasks A w p).1 ∧
    (verifyAddresses A w p).2 ≤ (verifyMasks A w p).2 + addressedMaskBudget n p.upper.length := by
  obtain ⟨same,paid⟩ := MeasuredUpperCertificateGuard.checkAddressed_refines A w p.factor
    (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2)
  exact finish_refines (k := p.factor)
    (fun _ => checkFlags A w (p.factor-1) (fun e => p.prices[(finProdFinEquiv e).val]) p.tree) same paid

theorem verifyAddresses_sound {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n)
    (accepted : (verifyAddresses A w p).1 = true) : RationalInstanceEdgeFactor.least A w = p.factor :=
  verifyMasks_sound A w p ((verifyAddresses_refines A w p).1 ▸ accepted)

def runAddresses (graph certificate : Bits) : Option Outcome × Nat :=
  let decoded := MeasuredRescaleWire.unpackPaid graph
  match decoded.1 with
  | none => (none,decoded.2)
  | some ⟨n,A,w⟩ =>
    let parsed := parseAssemblyRecorded (n := n) certificate
    (parsed.1.map fun (p,suffix) => (p.factor,verifyAddresses A w p,suffix),decoded.2+parsed.2)

theorem runAddresses_refines (graph certificate : Bits) :
    observed (runAddresses graph certificate) = observed (runMasks graph certificate) := by
  cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
  | none => simp [runAddresses,runMasks,observed,decoded]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp [runAddresses,runMasks,observed,decoded,parsed]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      simp [runAddresses,runMasks,observed,decoded,parsed,(verifyAddresses_refines A w p).1]

private def trimBudget {R : Type*} [Semiring R] (width : R) : R :=
  AddressedWordOutput.budget 28 (18*width+12) (2*width+1) width + 8*(2*width+2)

private def productBudget {R : Type*} [Semiring R] (width : R) : R :=
  MachineNaturalProduct.budget width + 8*(2*width+3)+trimBudget (2*width+1)+4

private def sumBudget {R : Type*} [Semiring R] (width : R) : R :=
  MachineNaturalSum.budget width + 8*(2*width+3)+trimBudget (width+1)+4

private def indexReadBudget {R : Type*} [Semiring R] (width : R) : R :=
  48*(width+1)^2+productBudget (2*width)+sumBudget (3*width)+128*(2*width+2)^2+6+7

private def upperAddressBudget {R : Type*} [Semiring R] (n rows : R) : R :=
  rows*MeasuredDirectDemandMask.tableBudget n (indexReadBudget n)+n*n*(indexReadBudget n*rows)

private theorem upperAddressBudget_eq (n rows : Nat) :
    upperAddressBudget n rows = addressedMaskBudget n rows := rfl

private theorem upperAddressBudget_mono {n rows span : Nat} (width : n ≤ span) (count : rows ≤ span) :
    upperAddressBudget n rows ≤ upperAddressBudget span span := by
  unfold upperAddressBudget indexReadBudget productBudget sumBudget trimBudget
    MeasuredDirectDemandMask.tableBudget BinaryArrayBatch.childCeiling
    MachineNaturalSum.budget MachineNaturalSum.fuel MachineNaturalProduct.budget MachineNaturalProduct.fuel
    AddressedWordOutput.budget
  gcongr

noncomputable def addressPolynomial : Polynomial Nat := upperAddressBudget X X

private theorem addressPolynomial_eval (span : Nat) :
    addressPolynomial.eval span = upperAddressBudget span span := by
  simp [addressPolynomial,upperAddressBudget,indexReadBudget,productBudget,sumBudget,trimBudget,
    MeasuredDirectDemandMask.tableBudget,BinaryArrayBatch.childCeiling,
    MachineNaturalSum.budget_eval,MachineNaturalProduct.budget_eval,AddressedWordOutput.budget_eval]

theorem runAddresses_polynomial (graph certificate : Bits) :
    recordedFee (runAddresses graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + addressPolynomial).eval
        (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add,addressPolynomial_eval]
  have base := runMasks_polynomial graph certificate
  have comparison : recordedFee (runAddresses graph certificate) ≤ recordedFee (runMasks graph certificate) +
      upperAddressBudget (graph.length+certificate.length+1) (graph.length+certificate.length+1) := by
    cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
    | none => simp [runAddresses,runMasks,decoded,recordedFee]
    | some data =>
      obtain ⟨n,A,w⟩ := data
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp [runAddresses,runMasks,decoded,parsed,recordedFee]
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have decoded' : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩ :=
          (MeasuredRescaleWire.unpackPaid_value graph).symm.trans decoded
        have parsed' : LeastFactorCertificateWire.parse certificate = some (p,suffix) :=
          (LeastFactorCertificateWire.parseTreeRecorded_value certificate).symm.trans
            ((LeastFactorCertificateWire.parseAssemblyRecorded_value certificate).symm.trans parsed)
        have nFits := (MeasuredRescaleWire.unpack_fields decoded').1
        have rowsFit := (LeastFactorCertificateWire.parsed_fields parsed').2.1
        have extra := upperAddressBudget_mono (span := graph.length+certificate.length+1)
          (n := n) (rows := p.upper.length) (by omega) (by omega)
        have paid := (verifyAddresses_refines A w p).2
        rw [upperAddressBudget_eq] at extra
        simp only [runAddresses,runMasks,decoded,parsed,recordedFee,Option.map_some,Option.getD_some]
        omega
  exact comparison.trans (Nat.add_le_add_right base _)


open MeasuredUpperCertificateGuard (checkPhysical physicalUpperBudget)
open PhysicalCertificateMaskReads (upperSupportCost)

def verifyPhysical {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (suffix : Bits) : Bool × Nat :=
  let upper := checkPhysical A w p.factor (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2) suffix
  finish upper p.factor fun _ =>
    checkFlags A w (p.factor-1) (fun e => p.prices[(finProdFinEquiv e).val]) p.tree

theorem verifyPhysical_refines {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (suffix : Bits) :
    (verifyPhysical A w p suffix).1 = (verifyMasks A w p).1 ∧
    (verifyPhysical A w p suffix).2 ≤ (verifyMasks A w p).2+physicalUpperBudget n p.upper.length := by
  obtain ⟨same,paid⟩ := MeasuredUpperCertificateGuard.checkPhysical_packed A w p.factor
    (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2) suffix
  exact finish_refines (k := p.factor)
    (fun _ => checkFlags A w (p.factor-1) (fun e => p.prices[(finProdFinEquiv e).val]) p.tree) same paid

theorem verifyPhysical_sound {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (suffix : Bits)
    (accepted : (verifyPhysical A w p suffix).1 = true) : RationalInstanceEdgeFactor.least A w = p.factor :=
  verifyMasks_sound A w p ((verifyPhysical_refines A w p suffix).1 ▸ accepted)

def runPhysical (graph certificate : Bits) : Option Outcome × Nat :=
  let decoded := MeasuredRescaleWire.unpackPaid graph
  match decoded.1 with
  | none => (none,decoded.2)
  | some ⟨n,A,w⟩ =>
    let parsed := parseAssemblyRecorded (n := n) certificate
    (parsed.1.map fun (p,suffix) => (p.factor,verifyPhysical A w p suffix,suffix),decoded.2+parsed.2)

theorem runPhysical_refines (graph certificate : Bits) :
    observed (runPhysical graph certificate) = observed (runMasks graph certificate) := by
  cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
  | none => simp [runPhysical,runMasks,observed,decoded]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp [runPhysical,runMasks,observed,decoded,parsed]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      simp [runPhysical,runMasks,observed,decoded,parsed,(verifyPhysical_refines A w p suffix).1]

noncomputable def physicalUpperPolynomial : Polynomial Nat := upperSupportCost X X

theorem runPhysical_polynomial (graph certificate : Bits) :
    recordedFee (runPhysical graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + physicalUpperPolynomial).eval
        (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add]
  simp only [physicalUpperPolynomial,PhysicalCertificateMaskReads.upperSupportCost_eval,Polynomial.eval_X]
  have base := runMasks_polynomial graph certificate
  have comparison : recordedFee (runPhysical graph certificate) ≤ recordedFee (runMasks graph certificate) +
      upperSupportCost (graph.length+certificate.length+1) (graph.length+certificate.length+1) := by
    cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
    | none => simp [runPhysical,runMasks,decoded,recordedFee]
    | some data =>
      obtain ⟨n,A,w⟩ := data
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp [runPhysical,runMasks,decoded,parsed,recordedFee]
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have decoded' : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩ :=
          (MeasuredRescaleWire.unpackPaid_value graph).symm.trans decoded
        have parsed' : LeastFactorCertificateWire.parse certificate = some (p,suffix) :=
          (LeastFactorCertificateWire.parseTreeRecorded_value certificate).symm.trans
            ((LeastFactorCertificateWire.parseAssemblyRecorded_value certificate).symm.trans parsed)
        have nFits := (MeasuredRescaleWire.unpack_fields decoded').1
        have rowsFit := (LeastFactorCertificateWire.parsed_fields parsed').2.1
        have extra := PhysicalCertificateMaskReads.upperSupportCost_mono
          (cap := graph.length+certificate.length+1) (n := n) (s := p.upper.length) (by omega) (by omega)
        have paid := (verifyPhysical_refines A w p suffix).2
        rw [PhysicalCertificateMaskReads.upperSupportCost_eq] at extra
        simp only [runPhysical,runMasks,decoded,parsed,recordedFee,Option.map_some,Option.getD_some]
        exact (Nat.add_le_add_left paid _).trans (by unfold physicalUpperBudget; omega)
  exact comparison.trans (Nat.add_le_add_right base _)


open AddressedRefutationPrices (lowerBudget)
open MeasuredFactorRefutation (checkPrices priceReadBudget)
open BinaryRational (Fraction StoredBounded)
open RationalExactEdgeOracle (Edge)

private def physicalPredecessor {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n)
    (suffix : Bits) : Bool × Nat :=
  let ready := AddressedRefutationPrices.prepare p.prices suffix
  let checked := checkPrices A w (p.factor-1) (AddressedRefutationPrices.observe ready) p.tree
  (checked.1,ready.operations+checked.2+4)

private theorem physicalPredecessor_refines {n width : Nat} (A : Adjacency n) (w : Weights n)
    (p : Packet n) (suffix : Bits) (fits : ∀ i : Fin (n*n), StoredBounded p.prices[i.val] width) :
    (physicalPredecessor A w p suffix).1 =
      (checkFlags A w (p.factor-1) (fun e => p.prices[(finProdFinEquiv e).val]) p.tree).1 ∧
    (physicalPredecessor A w p suffix).2 ≤
      (checkFlags A w (p.factor-1) (fun e => p.prices[(finProdFinEquiv e).val]) p.tree).2 +
        lowerBudget n (nodeCount p.tree) width := by
  let ready := AddressedRefutationPrices.prepare p.prices suffix
  let read := AddressedRefutationPrices.observe (n := n) ready
  let value := fun e : Edge n => p.prices[(finProdFinEquiv e).val]
  have same (e : Edge n) : (read e).1 = value e :=
    (AddressedRefutationPrices.observe_spec p.prices suffix e fits).1
  have paid (e : Edge n) : (read e).2 ≤ AddressedRefutationPrices.lookupBudget n width :=
    (AddressedRefutationPrices.observe_spec p.prices suffix e fits).2
  obtain ⟨result,cost⟩ := MeasuredFactorRefutation.checkPrices_refines A w (p.factor-1)
    read value (AddressedRefutationPrices.lookupBudget n width) same paid p.tree
  have install : ready.operations ≤ AddressedRefutationPrices.prepBudget n width :=
    AddressedRefutationPrices.prepare_paid p.prices suffix fits
  constructor
  · exact result
  · change ready.operations+(checkPrices A w (p.factor-1) read p.tree).2+4 ≤
      (checkFlags A w (p.factor-1) value p.tree).2 + lowerBudget n (nodeCount p.tree) width
    unfold lowerBudget priceReadBudget at *
    omega

def verifyPhysicalPrices {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (suffix : Bits) : Bool × Nat :=
  let upper := checkPhysical A w p.factor (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2) suffix
  finish upper p.factor fun _ => physicalPredecessor A w p suffix

theorem verifyPhysicalPrices_refines {n width : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n)
    (suffix : Bits) (fits : ∀ i : Fin (n*n), StoredBounded p.prices[i.val] width) :
    (verifyPhysicalPrices A w p suffix).1 = (verifyPhysical A w p suffix).1 ∧
    (verifyPhysicalPrices A w p suffix).2 ≤
      (verifyPhysical A w p suffix).2+lowerBudget n (nodeCount p.tree) width := by
  obtain ⟨same,paid⟩ := physicalPredecessor_refines A w p suffix fits
  exact finish_lower same paid

private theorem priceWidth_exists {n : Nat} (p : Packet n) :
    ∃ width : Nat, ∀ i : Fin (n*n), StoredBounded p.prices[i.val] width := by
  let size := fun i : Fin (n*n) => max p.prices[i.val].num.length p.prices[i.val].den.length
  refine ⟨Finset.univ.sup size,?_⟩
  intro i
  have cap : size i ≤ Finset.univ.sup size := Finset.le_sup (Finset.mem_univ i)
  exact ⟨(le_max_left _ _).trans cap,(le_max_right _ _).trans cap⟩

theorem verifyPhysicalPrices_value {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (suffix : Bits) :
    (verifyPhysicalPrices A w p suffix).1 = (verifyPhysical A w p suffix).1 := by
  obtain ⟨_,fits⟩ := priceWidth_exists p
  exact (verifyPhysicalPrices_refines A w p suffix fits).1

theorem verifyPhysicalPrices_sound {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (suffix : Bits)
    (accepted : (verifyPhysicalPrices A w p suffix).1 = true) : RationalInstanceEdgeFactor.least A w = p.factor :=
  verifyPhysical_sound A w p suffix (verifyPhysicalPrices_value A w p suffix ▸ accepted)

def runPhysicalPrices (graph certificate : Bits) : Option Outcome × Nat :=
  let decoded := MeasuredRescaleWire.unpackPaid graph
  match decoded.1 with
  | none => (none,decoded.2)
  | some ⟨n,A,w⟩ =>
    let parsed := parseAssemblyRecorded (n := n) certificate
    (parsed.1.map fun (p,suffix) => (p.factor,verifyPhysicalPrices A w p suffix,suffix),decoded.2+parsed.2)

theorem runPhysicalPrices_refines (graph certificate : Bits) :
    observed (runPhysicalPrices graph certificate) = observed (runPhysical graph certificate) := by
  cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
  | none => simp [runPhysicalPrices,runPhysical,observed,decoded]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp [runPhysicalPrices,runPhysical,observed,decoded,parsed]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      simp [runPhysicalPrices,runPhysical,observed,decoded,parsed,verifyPhysicalPrices_value]

noncomputable def physicalPricePolynomial : Polynomial Nat := lowerBudget X X X

theorem runPhysicalPrices_polynomial (graph certificate : Bits) :
    recordedFee (runPhysicalPrices graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + physicalUpperPolynomial +
        physicalPricePolynomial).eval (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add]
  simp only [physicalPricePolynomial,AddressedRefutationPrices.lowerBudget_eval,Polynomial.eval_X]
  have base := runPhysical_polynomial graph certificate
  have comparison : recordedFee (runPhysicalPrices graph certificate) ≤
      recordedFee (runPhysical graph certificate) +
        lowerBudget (graph.length+certificate.length+1) (graph.length+certificate.length+1)
          (graph.length+certificate.length+1) := by
    cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
    | none => simp [runPhysicalPrices,runPhysical,decoded,recordedFee]
    | some data =>
      obtain ⟨n,A,w⟩ := data
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp [runPhysicalPrices,runPhysical,decoded,parsed,recordedFee]
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have decoded' : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩ :=
          (MeasuredRescaleWire.unpackPaid_value graph).symm.trans decoded
        have parsed' : LeastFactorCertificateWire.parse certificate = some (p,suffix) :=
          (LeastFactorCertificateWire.parseTreeRecorded_value certificate).symm.trans
            ((LeastFactorCertificateWire.parseAssemblyRecorded_value certificate).symm.trans parsed)
        have nFits := (MeasuredRescaleWire.unpack_fields decoded').1
        have nodesFit := LeastFactorCertificateWire.parse_tree_nodes parsed'
        have priceFits (i : Fin (n*n)) : StoredBounded p.prices[i.val] certificate.length := by
          simpa only [Equiv.apply_symm_apply] using
            (LeastFactorCertificateWire.parsed_fields parsed').2.2.2
              ((finProdFinEquiv : Edge n ≃ Fin (n*n)).symm i)
        have extra := AddressedRefutationPrices.lowerBudget_mono
          (nn := graph.length+certificate.length+1) (nnodes := graph.length+certificate.length+1)
          (wwidth := graph.length+certificate.length+1) (n := n) (nodes := nodeCount p.tree)
          (width := certificate.length) (by omega) (by omega) (by omega)
        have paid := (verifyPhysicalPrices_refines A w p suffix priceFits).2
        simp only [runPhysicalPrices,runPhysical,decoded,parsed,recordedFee,Option.map_some,Option.getD_some]
        omega
  exact comparison.trans (Nat.add_le_add_right base _)


open MeasuredFactorRefutation (checkPhysicalMasks physicalMaskCost physicalMaskBudget)

private def physicalPredecessorMasks {n : Nat} (A : Adjacency n) (w : Weights n)
    (p : Packet n) (suffix : Bits) : Bool × Nat :=
  let ready := AddressedRefutationPrices.prepare p.prices suffix
  let checked := checkPhysicalMasks A w (p.factor-1) (AddressedRefutationPrices.observe ready) p.tree suffix
  (checked.1,ready.operations+checked.2+4)

private theorem physicalPredecessorMasks_refines {n : Nat} (A : Adjacency n) (w : Weights n)
    (p : Packet n) (suffix : Bits) :
    (physicalPredecessorMasks A w p suffix).1 = (physicalPredecessor A w p suffix).1 ∧
      (physicalPredecessorMasks A w p suffix).2 ≤
        (physicalPredecessor A w p suffix).2+physicalMaskBudget n (nodeCount p.tree) := by
  let ready := AddressedRefutationPrices.prepare p.prices suffix
  let read := AddressedRefutationPrices.observe (n := n) ready
  obtain ⟨same,paid⟩ := MeasuredFactorRefutation.checkPhysicalMasks_refines A w (p.factor-1) read p.tree suffix
  constructor
  · exact same
  · change ready.operations+(checkPhysicalMasks A w (p.factor-1) read p.tree suffix).2+4 ≤
      ready.operations+(checkPrices A w (p.factor-1) read p.tree).2+4+physicalMaskBudget n (nodeCount p.tree)
    omega

def verifyPhysicalTree {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (suffix : Bits) : Bool × Nat :=
  let upper := checkPhysical A w p.factor (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2) suffix
  finish upper p.factor fun _ => physicalPredecessorMasks A w p suffix

theorem verifyPhysicalTree_refines {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n)
    (suffix : Bits) :
    (verifyPhysicalTree A w p suffix).1 = (verifyPhysicalPrices A w p suffix).1 ∧
    (verifyPhysicalTree A w p suffix).2 ≤
      (verifyPhysicalPrices A w p suffix).2+physicalMaskBudget n (nodeCount p.tree) := by
  obtain ⟨same,paid⟩ := physicalPredecessorMasks_refines A w p suffix
  exact finish_lower same paid

theorem verifyPhysicalTree_sound {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (suffix : Bits)
    (accepted : (verifyPhysicalTree A w p suffix).1 = true) : RationalInstanceEdgeFactor.least A w = p.factor :=
  verifyPhysicalPrices_sound A w p suffix ((verifyPhysicalTree_refines A w p suffix).1 ▸ accepted)

def runPhysicalTree (graph certificate : Bits) : Option Outcome × Nat :=
  let decoded := MeasuredRescaleWire.unpackPaid graph
  match decoded.1 with
  | none => (none,decoded.2)
  | some ⟨n,A,w⟩ =>
    let parsed := parseAssemblyRecorded (n := n) certificate
    (parsed.1.map fun (p,suffix) => (p.factor,verifyPhysicalTree A w p suffix,suffix),decoded.2+parsed.2)

theorem runPhysicalTree_refines (graph certificate : Bits) :
    observed (runPhysicalTree graph certificate) = observed (runPhysicalPrices graph certificate) := by
  cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
  | none => simp [runPhysicalTree,runPhysicalPrices,observed,decoded]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp [runPhysicalTree,runPhysicalPrices,observed,decoded,parsed]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      simp [runPhysicalTree,runPhysicalPrices,observed,decoded,parsed,(verifyPhysicalTree_refines A w p suffix).1]

noncomputable def physicalMaskPolynomial : Polynomial Nat := physicalMaskCost X X

theorem runPhysicalTree_polynomial (graph certificate : Bits) :
    recordedFee (runPhysicalTree graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + physicalUpperPolynomial +
        physicalPricePolynomial + physicalMaskPolynomial).eval (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add]
  simp only [physicalMaskPolynomial,MeasuredFactorRefutation.physicalMaskCost_eval,Polynomial.eval_X]
  have base := runPhysicalPrices_polynomial graph certificate
  have comparison : recordedFee (runPhysicalTree graph certificate) ≤
      recordedFee (runPhysicalPrices graph certificate) +
        physicalMaskCost (graph.length+certificate.length+1) (graph.length+certificate.length+1) := by
    cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
    | none => simp [runPhysicalTree,runPhysicalPrices,decoded,recordedFee]
    | some data =>
      obtain ⟨n,A,w⟩ := data
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp [runPhysicalTree,runPhysicalPrices,decoded,parsed,recordedFee]
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have decoded' : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩ :=
          (MeasuredRescaleWire.unpackPaid_value graph).symm.trans decoded
        have parsed' : LeastFactorCertificateWire.parse certificate = some (p,suffix) :=
          (LeastFactorCertificateWire.parseTreeRecorded_value certificate).symm.trans
            ((LeastFactorCertificateWire.parseAssemblyRecorded_value certificate).symm.trans parsed)
        have nFits := (MeasuredRescaleWire.unpack_fields decoded').1
        have nodesFit := LeastFactorCertificateWire.parse_tree_nodes parsed'
        have extra := MeasuredFactorRefutation.physicalMaskCost_mono
          (cap := graph.length+certificate.length+1) (limit := graph.length+certificate.length+1)
          (n := n) (nodes := nodeCount p.tree) (by omega) (by omega)
        have paid := (verifyPhysicalTree_refines A w p suffix).2
        rw [MeasuredFactorRefutation.physicalMaskCost_nat] at extra
        simp only [runPhysicalTree,runPhysicalPrices,decoded,parsed,recordedFee,Option.map_some,Option.getD_some]
        omega
  exact comparison.trans (Nat.add_le_add_right base _)

private def physicalWeightedPredecessor {n : Nat} (A : Adjacency n) (w : Weights n)
    (p : Packet n) (suffix : Bits) (weight : RationalExactEdgeOracle.Edge n → BinaryRational.Fraction × Nat) :
    Bool × Nat :=
  let ready := AddressedRefutationPrices.prepare p.prices suffix
  let checked := MeasuredFactorRefutation.checkPhysicalWeights A w (p.factor-1)
    (AddressedRefutationPrices.observe ready) weight p.tree suffix
  (checked.1,ready.operations+checked.2+4)

def verifyPhysicalWeights {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n)
    (graph suffix : Bits) : Bool × Nat :=
  let ready := AddressedCertificateWeights.prepare w graph
  let weights := AddressedCertificateWeights.materialize (n := n) ready
  let read := AddressedRefutationPrices.observe ready
  let upper := MeasuredUpperCertificateGuard.checkPhysicalWeights A weights.1 p.factor
    (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2) suffix read
  let checked := finish upper p.factor fun _ => physicalWeightedPredecessor A weights.1 p suffix read
  (checked.1,ready.operations+weights.2+checked.2+4)

set_option maxHeartbeats 1000000 in
theorem verifyPhysicalWeights_refines {n width : Nat} (A : Adjacency n) (w : Weights n)
    (p : Packet n) (graph suffix : Bits)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (verifyPhysicalWeights A w p graph suffix).1 = (verifyPhysicalTree A w p suffix).1 ∧
    (verifyPhysicalWeights A w p graph suffix).2 ≤
      (verifyPhysicalTree A w p suffix).2+AddressedCertificateWeights.budget n width := by
  let ready := AddressedCertificateWeights.prepare w graph
  let read := AddressedRefutationPrices.observe (n := n) ready
  let cap := AddressedRefutationPrices.lookupBudget n width
  let extra := n*n*cap
  let old := checkPhysical A w p.factor (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2) suffix
  let newer := MeasuredUpperCertificateGuard.checkPhysicalWeights A w p.factor
    (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2) suffix read
  let lower := fun _ : Unit => physicalWeightedPredecessor A w p suffix read
  let previous := fun _ : Unit => physicalPredecessorMasks A w p suffix
  have same (e) : (read e).1 = w[e.1.val][e.2.val] :=
    (AddressedCertificateWeights.observe_spec w graph e fits).1
  have paid (e) : (read e).2 ≤ cap := (AddressedCertificateWeights.observe_spec w graph e fits).2
  obtain ⟨matrix, matrixFee⟩ := AddressedCertificateWeights.materialize_spec w graph fits
  have install := AddressedCertificateWeights.prepare_paid w graph fits
  have upper : newer.1 = old.1 ∧ newer.2 ≤ old.2+extra :=
    MeasuredUpperCertificateGuard.checkPhysicalWeights_refines A w p.factor _ _ suffix read same paid
  have lowerRef : (lower ()).1 = (previous ()).1 ∧ (lower ()).2 ≤ (previous ()).2+extra := by
    obtain ⟨value, bound⟩ := MeasuredFactorRefutation.checkPhysicalWeights_refines A w (p.factor-1)
      (AddressedRefutationPrices.observe (AddressedRefutationPrices.prepare p.prices suffix))
      read p.tree suffix same paid
    constructor
    · exact value
    · simp only [lower,physicalWeightedPredecessor,previous,physicalPredecessorMasks,extra]
      change _ ≤ _ + n*n*cap at bound
      omega
  have finishU := finish_refines (k := p.factor) lower upper.1 upper.2
  have finishL := finish_lower (upper := old) (k := p.factor) lowerRef.1 lowerRef.2
  constructor
  · unfold verifyPhysicalWeights verifyPhysicalTree
    dsimp only
    rw [matrix]
    exact finishU.1.trans finishL.1
  · unfold verifyPhysicalWeights verifyPhysicalTree
    dsimp only
    rw [matrix]
    change ready.operations+(AddressedCertificateWeights.materialize (n := n) ready).2+
        (finish newer p.factor lower).2+4 ≤
      (finish old p.factor previous).2+AddressedCertificateWeights.budget n width
    have a := finishU.2
    have b := finishL.2
    unfold AddressedCertificateWeights.budget
    dsimp only
    change ready.operations ≤ _ at install
    change (AddressedCertificateWeights.materialize (n := n) ready).2 ≤ _ at matrixFee
    change (finish newer p.factor lower).2 ≤ (finish old p.factor lower).2+n*n*cap at a
    change (finish old p.factor lower).2 ≤ (finish old p.factor previous).2+n*n*cap at b
    dsimp only [cap] at a b
    omega

theorem verifyPhysicalWeights_sound {n width : Nat} (A : Adjacency n) (w : Weights n)
    (p : Packet n) (graph suffix : Bits)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width)
    (accepted : (verifyPhysicalWeights A w p graph suffix).1 = true) :
    RationalInstanceEdgeFactor.least A w = p.factor :=
  verifyPhysicalTree_sound A w p suffix ((verifyPhysicalWeights_refines A w p graph suffix fits).1 ▸ accepted)

def runPhysicalWeights (graph certificate : Bits) : Option Outcome × Nat :=
  let decoded := MeasuredRescaleWire.unpackPaid graph
  match decoded.1 with
  | none => (none,decoded.2)
  | some ⟨n,A,w⟩ =>
    let parsed := parseAssemblyRecorded (n := n) certificate
    (parsed.1.map fun (p,suffix) => (p.factor,verifyPhysicalWeights A w p graph suffix,suffix),decoded.2+parsed.2)

theorem runPhysicalWeights_refines (graph certificate : Bits) :
    observed (runPhysicalWeights graph certificate) = observed (runPhysicalTree graph certificate) := by
  cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
  | none => simp [runPhysicalWeights,runPhysicalTree,observed,decoded]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp [runPhysicalWeights,runPhysicalTree,observed,decoded,parsed]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      have original : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩ :=
        (MeasuredRescaleWire.unpackPaid_value graph).symm.trans decoded
      have bounded := (MeasuredRescaleWire.unpack_fields original).2
      simp [runPhysicalWeights,runPhysicalTree,observed,decoded,parsed,
        (verifyPhysicalWeights_refines A w p graph suffix bounded).1]

noncomputable def physicalWeightPolynomial : Polynomial Nat := AddressedCertificateWeights.budget X X

theorem runPhysicalWeights_polynomial (graph certificate : Bits) :
    recordedFee (runPhysicalWeights graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + physicalUpperPolynomial +
        physicalPricePolynomial + physicalMaskPolynomial + physicalWeightPolynomial).eval
          (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add]
  simp only [physicalWeightPolynomial,AddressedCertificateWeights.budget_eval,Polynomial.eval_X]
  have base := runPhysicalTree_polynomial graph certificate
  have comparison : recordedFee (runPhysicalWeights graph certificate) ≤
      recordedFee (runPhysicalTree graph certificate) +
        AddressedCertificateWeights.budget (graph.length+certificate.length+1) (graph.length+certificate.length+1) := by
    cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
    | none => simp [runPhysicalWeights,runPhysicalTree,decoded,recordedFee]
    | some data =>
      obtain ⟨n,A,w⟩ := data
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp [runPhysicalWeights,runPhysicalTree,decoded,parsed,recordedFee]
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have origin : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩ :=
          (MeasuredRescaleWire.unpackPaid_value graph).symm.trans decoded
        obtain ⟨size,bounded⟩ := MeasuredRescaleWire.unpack_fields origin
        have extra := AddressedCertificateWeights.budget_mono
          (cap := graph.length+certificate.length+1) (limit := graph.length+certificate.length+1)
          (width := graph.length) (n := n) (by omega) (by omega)
        have paid := (verifyPhysicalWeights_refines A w p graph suffix bounded).2
        simp only [runPhysicalWeights,runPhysicalTree,decoded,parsed,recordedFee,Option.map_some,Option.getD_some]
        omega
  exact comparison.trans (Nat.add_le_add_right base _)

open RationalClippedThresholdDistance (prepareRows demandsPrepared)

private def predecessorOnDemands {n : Nat} (A : Adjacency n) (D : List (RationalExactEdgeOracle.Edge n))
    (p : Packet n) (suffix : Bits) (read : BinaryFractionalWalkOracle.Cost n) : Bool × Nat :=
  let ready := AddressedRefutationPrices.prepare p.prices suffix
  let lower := MeasuredFactorRefutation.checkPhysicalWeightsOn A D (p.factor-1)
    (AddressedRefutationPrices.observe ready) read p.tree suffix
  (lower.1,ready.operations+lower.2+4)

private def finishOnDemands {n : Nat} (A : Adjacency n) (D : List (RationalExactEdgeOracle.Edge n))
    (p : Packet n) (suffix : Bits) (read : BinaryFractionalWalkOracle.Cost n) (upper : Bool × Nat) : Bool × Nat :=
  finish upper p.factor fun _ => predecessorOnDemands A D p suffix read

private def verifyOnDemands {n : Nat} (A : Adjacency n) (D : List (RationalExactEdgeOracle.Edge n))
    (p : Packet n) (suffix : Bits) (read : BinaryFractionalWalkOracle.Cost n) : Bool × Nat :=
  let upper := MeasuredUpperCertificateGuard.checkPhysicalWeightsOn A D p.factor
    (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2) suffix read
  finishOnDemands A D p suffix read upper

private theorem verifyOnDemands_refines {n : Nat} (A : Adjacency n) (w : Weights n)
    (p : Packet n) (suffix : Bits) (read : BinaryFractionalWalkOracle.Cost n) :
    let table := prepareRows A w
    let demands := demandsPrepared table.1
    let actual := verifyOnDemands A demands.1 p suffix read
    let upper := MeasuredUpperCertificateGuard.checkPhysicalWeights A w p.factor
      (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2) suffix read
    let old := finish upper p.factor fun _ => physicalWeightedPredecessor A w p suffix read
    actual.1 = old.1 ∧ actual.2+table.2+demands.2 ≤ old.2 := by
  let table := prepareRows A w
  let D := demandsPrepared table.1
  let ready := AddressedRefutationPrices.prepare p.prices suffix
  let price := AddressedRefutationPrices.observe (n := n) ready
  let masks := fun i : Fin p.upper.length => (p.upper.get i).1
  let mass := fun i : Fin p.upper.length => (p.upper.get i).2
  let upper := MeasuredUpperCertificateGuard.checkPhysicalWeightsOn A D.1 p.factor masks mass suffix read
  let oldU := MeasuredUpperCertificateGuard.checkPhysicalWeights A w p.factor masks mass suffix read
  let lower := MeasuredFactorRefutation.checkPhysicalWeightsOn A D.1 (p.factor-1) price read p.tree suffix
  let oldL := MeasuredFactorRefutation.checkPhysicalWeights A w (p.factor-1) price read p.tree suffix
  let liftLower := fun r : Bool × Nat => (r.1,ready.operations+r.2+4)
  change (finish upper p.factor (fun _ => liftLower lower)).1 =
      (finish oldU p.factor (fun _ => liftLower oldL)).1 ∧
    (finish upper p.factor (fun _ => liftLower lower)).2+table.2+D.2 ≤
      (finish oldU p.factor (fun _ => liftLower oldL)).2
  have replacedU : oldU = (upper.1,upper.2+table.2+D.2) :=
    MeasuredUpperCertificateGuard.checkPhysicalWeights_eq A w p.factor masks mass suffix read
  have replacedL : oldL = (lower.1,lower.2+table.2+D.2) :=
    MeasuredFactorRefutation.checkPhysicalWeights_eq A w (p.factor-1) price read p.tree suffix
  rw [replacedU,replacedL]
  simp only [finish,liftLower]
  split
  · split
    · exact ⟨rfl,by omega⟩
    · exact ⟨rfl,by omega⟩
  · exact ⟨rfl,by omega⟩

/-- Both certificate phases share the threshold demands computed from the
addressed graph lengths. -/
def verifyPhysicalDistancesUsing {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (p : Packet n) (suffix : Bits) : Bool × Nat :=
  let read := AddressedRefutationPrices.observe (n := n) ready
  let table := AddressedCertificateDistances.table A read
  let demands := demandsPrepared table.1
  let checked := verifyOnDemands A demands.1 p suffix read
  (checked.1,ready.operations+table.2+demands.2+checked.2+4)

def verifyPhysicalDistances {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n)
    (graph suffix : Bits) : Bool × Nat :=
  verifyPhysicalDistancesUsing A (AddressedCertificateWeights.prepare w graph) p suffix

def physicalDistanceCost {R : Type*} [Semiring R] (n width : R) : R :=
  AddressedCertificateDistances.readBudget n (AddressedRefutationPrices.lookupBudget n width)

private theorem distance_readCost_eval (n width : Polynomial Nat) (span : Nat) :
    (AddressedRefutationPrices.lookupBudget n width).eval span =
      AddressedRefutationPrices.lookupBudget (n.eval span) (width.eval span) := by
  simp [AddressedRefutationPrices.lookupBudget,PhysicalCertificateMaskReads.wordCacheLookupBudget,
    PhysicalCertificateMaskReads.checkedEdgeIndexCost_eval,AddressedVectorSetup.heapBudget,
    AddressedVectorRead.budget_eval]

theorem physicalDistanceCost_eval (n width : Polynomial Nat) (span : Nat) :
    (physicalDistanceCost n width).eval span = physicalDistanceCost (n.eval span) (width.eval span) := by
  unfold physicalDistanceCost
  rw [AddressedCertificateDistances.readBudget_eval, distance_readCost_eval]

private theorem distance_readCost_mono {n cap width limit : Nat}
    (dims : n ≤ cap) (bits : width ≤ limit) :
    AddressedRefutationPrices.lookupBudget n width ≤ AddressedRefutationPrices.lookupBudget cap limit := by
  have index := PhysicalCertificateMaskReads.checkedEdgeIndexCost_mono dims
  unfold AddressedRefutationPrices.lookupBudget PhysicalCertificateMaskReads.wordCacheLookupBudget
    AddressedVectorSetup.heapBudget AddressedVectorRead.budget
  dsimp only [AddressedVectorSetup.heapBudget,AddressedVectorRead.keyBudget]
  gcongr

theorem physicalDistanceCost_mono {n cap width limit : Nat}
    (dims : n ≤ cap) (bits : width ≤ limit) : physicalDistanceCost n width ≤ physicalDistanceCost cap limit := by
  unfold physicalDistanceCost
  exact AddressedCertificateDistances.readBudget_mono dims (distance_readCost_mono dims bits)

set_option maxHeartbeats 1000000 in
theorem verifyPhysicalDistances_refines {n width : Nat} (A : Adjacency n) (w : Weights n)
    (p : Packet n) (graph suffix : Bits)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (verifyPhysicalDistances A w p graph suffix).1 = (verifyPhysicalWeights A w p graph suffix).1 ∧
    (verifyPhysicalDistances A w p graph suffix).2 ≤
      (verifyPhysicalWeights A w p graph suffix).2+physicalDistanceCost n width := by
  let ready := AddressedCertificateWeights.prepare w graph
  let read := AddressedRefutationPrices.observe (n := n) ready
  have same (e : RationalExactEdgeOracle.Edge n) :
      (read e).1 = (RationalEdgeThresholds.cost w e).1 :=
    (AddressedCertificateWeights.observe_spec w graph e fits).1
  have fee (e : RationalExactEdgeOracle.Edge n) :
      (read e).2 ≤ AddressedRefutationPrices.lookupBudget n width :=
    (AddressedCertificateWeights.observe_spec w graph e fits).2
  obtain ⟨rowsSame, rowsPaid⟩ := AddressedCertificateDistances.table_refines A w read same fee
  have weights := (AddressedCertificateWeights.materialize_spec w graph fits).1
  have checked := verifyOnDemands_refines A w p suffix read
  unfold verifyPhysicalDistances verifyPhysicalDistancesUsing verifyPhysicalWeights
  dsimp only
  change (AddressedCertificateDistances.table A _).1 = _ at rowsSame
  dsimp only [read,ready] at rowsSame weights
  rw [rowsSame,weights]
  constructor
  · exact checked.1
  · have spend := checked.2
    dsimp only [read,ready] at spend rowsPaid
    unfold physicalDistanceCost
    omega

theorem verifyPhysicalDistances_sound {n width : Nat} (A : Adjacency n) (w : Weights n)
    (p : Packet n) (graph suffix : Bits)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width)
    (accepted : (verifyPhysicalDistances A w p graph suffix).1 = true) :
    RationalInstanceEdgeFactor.least A w = p.factor :=
  verifyPhysicalWeights_sound A w p graph suffix fits
    ((verifyPhysicalDistances_refines A w p graph suffix fits).1 ▸ accepted)

def runPhysicalDistances (graph certificate : Bits) : Option Outcome × Nat :=
  let decoded := MeasuredRescaleWire.unpackPaid graph
  match decoded.1 with
  | none => (none,decoded.2)
  | some ⟨n,A,w⟩ =>
    let parsed := parseAssemblyRecorded (n := n) certificate
    (parsed.1.map fun (p,suffix) => (p.factor,verifyPhysicalDistances A w p graph suffix,suffix),decoded.2+parsed.2)

theorem runPhysicalDistances_refines (graph certificate : Bits) :
    observed (runPhysicalDistances graph certificate) = observed (runPhysicalWeights graph certificate) := by
  cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
  | none => simp [runPhysicalDistances,runPhysicalWeights,observed,decoded]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
    | none => simp [runPhysicalDistances,runPhysicalWeights,observed,decoded,parsed]
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      have original : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩ :=
        (MeasuredRescaleWire.unpackPaid_value graph).symm.trans decoded
      have bounded := (MeasuredRescaleWire.unpack_fields original).2
      simp [runPhysicalDistances,runPhysicalWeights,observed,decoded,parsed,
        (verifyPhysicalDistances_refines A w p graph suffix bounded).1]

noncomputable def physicalDistancePolynomial : Polynomial Nat := physicalDistanceCost X X

theorem runPhysicalDistances_polynomial (graph certificate : Bits) :
    recordedFee (runPhysicalDistances graph certificate) ≤
      (budgetPolynomial + maskPolynomial + refutationMaskPolynomial + physicalUpperPolynomial +
        physicalPricePolynomial + physicalMaskPolynomial + physicalWeightPolynomial + physicalDistancePolynomial).eval
          (graph.length+certificate.length+1) := by
  rw [Polynomial.eval_add]
  simp only [physicalDistancePolynomial,physicalDistanceCost_eval,Polynomial.eval_X]
  have base := runPhysicalWeights_polynomial graph certificate
  have comparison : recordedFee (runPhysicalDistances graph certificate) ≤
      recordedFee (runPhysicalWeights graph certificate) +
        physicalDistanceCost (graph.length+certificate.length+1) (graph.length+certificate.length+1) := by
    cases decoded : (MeasuredRescaleWire.unpackPaid graph).1 with
    | none => simp [runPhysicalDistances,runPhysicalWeights,decoded,recordedFee]
    | some data =>
      obtain ⟨n,A,w⟩ := data
      cases parsed : (parseAssemblyRecorded (n := n) certificate).1 with
      | none => simp [runPhysicalDistances,runPhysicalWeights,decoded,parsed,recordedFee]
      | some pair =>
        obtain ⟨p,suffix⟩ := pair
        have origin : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩ :=
          (MeasuredRescaleWire.unpackPaid_value graph).symm.trans decoded
        obtain ⟨size,bounded⟩ := MeasuredRescaleWire.unpack_fields origin
        have extra := physicalDistanceCost_mono
          (cap := graph.length+certificate.length+1) (limit := graph.length+certificate.length+1)
          (width := graph.length) (n := n) (by omega) (by omega)
        have paid := (verifyPhysicalDistances_refines A w p graph suffix bounded).2
        simp only [runPhysicalDistances,runPhysicalWeights,decoded,parsed,recordedFee,Option.map_some,Option.getD_some]
        omega
  exact comparison.trans (Nat.add_le_add_right base _)

private def massFields {n : Nat} (p : Packet n) : Vector BinaryRational.Fraction p.upper.length :=
  ⟨(p.upper.map Prod.snd).toArray,by simp⟩

private theorem massFields_read {n : Nat} (p : Packet n) (i : Fin p.upper.length) :
    (massFields p)[i.val] = (p.upper.get i).2 := by
  simp [massFields,Vector.getElem_mk]

private def verifyPhysicalMassesWithTableAndChecks {n : Nat} (ready : AddressedRefutationPrices.Prepared)
    (table : RationalClippedThresholdDistance.Rows n × Nat)
    (p : Packet n) (suffix : Bits)
    (upperFor : List (RationalExactEdgeOracle.Edge n) → (RationalExactEdgeOracle.Edge n → BinaryRational.Fraction × Nat) →
      (Fin p.upper.length → BinaryRational.Fraction × Nat) → Bool × Nat)
    (finishFor : List (RationalExactEdgeOracle.Edge n) → (Bool × Nat) → Bool × Nat) : Bool × Nat :=
  let read := AddressedRefutationPrices.observe (n := n) ready
  let demands := demandsPrepared table.1
  let fields := AddressedFractionFieldCache.prepare (massFields p) suffix
  let readMass := AddressedFractionFieldCache.observe fields
  let upper := upperFor demands.1 read readMass
  let checked := finishFor demands.1 upper
  (checked.1,ready.operations+table.2+demands.2+checked.2+4+fields.operations+4*p.upper.length+4)

private def verifyPhysicalMassesWithTableAndFinish {n : Nat} (A : Adjacency n)
    (ready : AddressedRefutationPrices.Prepared) (table : RationalClippedThresholdDistance.Rows n × Nat)
    (p : Packet n) (suffix : Bits)
    (finishFor : List (RationalExactEdgeOracle.Edge n) → (Bool × Nat) → Bool × Nat) : Bool × Nat :=
  verifyPhysicalMassesWithTableAndChecks ready table p suffix
    (fun D => MeasuredUpperCertificateGuard.checkPhysicalWeightsAndMassesOn A D p.factor
      (fun i => (p.upper.get i).1) suffix) finishFor

private def verifyPhysicalMassesWithTable {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (table : RationalClippedThresholdDistance.Rows n × Nat)
    (p : Packet n) (suffix : Bits) : Bool × Nat :=
  verifyPhysicalMassesWithTableAndFinish A ready table p suffix
    (fun D => finishOnDemands A D p suffix (AddressedRefutationPrices.observe ready))

/-- Run the literal upper check with the original mass fraction fields stored
separately from the physical support masks. -/
def verifyPhysicalMassesUsing {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (p : Packet n) (suffix : Bits) : Bool × Nat :=
  verifyPhysicalMassesWithTable A ready
    (AddressedCertificateDistances.table A (AddressedRefutationPrices.observe ready)) p suffix

def physicalMassBudget {R : Type*} [Semiring R] (n s width : R) : R :=
  let cap := AddressedFractionFieldCache.lookupBudget s width
  AddressedFractionFieldCache.prepBudget s width+(s*(cap+3)+2+n*n*(s*cap))+4*s+4

set_option maxHeartbeats 1000000 in
theorem verifyPhysicalMassesUsing_refines {n width : Nat}
    (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared) (p : Packet n) (suffix : Bits)
    (fits : ∀ i : Fin p.upper.length, BinaryRational.StoredBounded (p.upper.get i).2 width) :
    (verifyPhysicalMassesUsing A ready p suffix).1 = (verifyPhysicalDistancesUsing A ready p suffix).1 ∧
    (verifyPhysicalMassesUsing A ready p suffix).2 ≤
      (verifyPhysicalDistancesUsing A ready p suffix).2 + physicalMassBudget n p.upper.length width := by
  let masses := massFields p
  let fields := AddressedFractionFieldCache.prepare masses suffix
  let readMass := AddressedFractionFieldCache.observe (size := p.upper.length) fields
  let read := AddressedRefutationPrices.observe (n := n) ready
  let table := AddressedCertificateDistances.table A read
  let D := (demandsPrepared table.1).1
  let cap := AddressedFractionFieldCache.lookupBudget p.upper.length width
  have within (i : Fin p.upper.length) : BinaryRational.StoredBounded masses[i.val] width := by
    rw [show masses[i.val] = (p.upper.get i).2 from massFields_read p i]
    exact fits i
  have same (i : Fin p.upper.length) : (readMass i).1 = (p.upper.get i).2 :=
    (AddressedFractionFieldCache.observe_spec masses suffix i within).1.trans (massFields_read p i)
  have paid (i : Fin p.upper.length) : (readMass i).2 ≤ cap :=
    (AddressedFractionFieldCache.observe_spec masses suffix i within).2
  have upper := MeasuredUpperCertificateGuard.checkPhysicalWeightsAndMassesOn_refines A D p.factor
    (fun i => (p.upper.get i).1) (fun i => (p.upper.get i).2) suffix read readMass same paid
  have install := AddressedFractionFieldCache.prepare_paid masses suffix within
  have compared := finish_refines (k := p.factor) (fun _ => predecessorOnDemands A D p suffix read)
    upper.1 upper.2
  constructor
  · exact compared.1
  · unfold verifyPhysicalMassesUsing verifyPhysicalMassesWithTable verifyPhysicalMassesWithTableAndFinish
      verifyPhysicalMassesWithTableAndChecks verifyPhysicalDistancesUsing physicalMassBudget verifyOnDemands finishOnDemands
    dsimp only
    have fee := compared.2
    dsimp only [masses,fields,readMass,read,table,D,cap] at fee install
    omega

/-- Check the original threshold path requirements using physical flags for
the reached arc tests in the shared distance recurrence. -/
def verifyPhysicalGraphUsing {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (p : Packet n) (graph suffix : Bits) : Bool × Nat :=
  let adj := PhysicalRefutationMasks.prepare A graph
  let read := AddressedRefutationPrices.observe (n := n) ready
  let table := AddressedGraphRelaxation.table adj.1 read
  let result := verifyPhysicalMassesWithTable A ready table p suffix
  (result.1,result.2+adj.2+4)

def physicalGraphBudget {R : Type*} [Semiring R] (n : R) : R :=
  PhysicalRefutationMasks.prepCost n +
    AddressedCertificateDistances.readBudget n (PhysicalRefutationMasks.readCost n)+4

theorem physicalGraphBudget_eval (n : Polynomial Nat) (span : Nat) :
    (physicalGraphBudget n).eval span = physicalGraphBudget (n.eval span) := by
  simp only [physicalGraphBudget,Polynomial.eval_add,Polynomial.eval_ofNat,
    PhysicalRefutationMasks.prepCost_eval,AddressedCertificateDistances.readBudget_eval,
    PhysicalRefutationMasks.readCost_eval]

theorem physicalGraphBudget_mono {n cap : Nat} (fit : n ≤ cap) :
    physicalGraphBudget n ≤ physicalGraphBudget cap :=
  Nat.add_le_add_right
    (Nat.add_le_add (PhysicalRefutationMasks.prepCost_mono fit)
      (AddressedCertificateDistances.readBudget_mono fit (PhysicalRefutationMasks.readCost_mono fit))) 4

theorem verifyPhysicalGraphUsing_refines {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (p : Packet n) (graph suffix : Bits) :
    (verifyPhysicalGraphUsing A ready p graph suffix).1 = (verifyPhysicalMassesUsing A ready p suffix).1 ∧
    (verifyPhysicalGraphUsing A ready p graph suffix).2 ≤
      (verifyPhysicalMassesUsing A ready p suffix).2+physicalGraphBudget n := by
  let read := AddressedRefutationPrices.observe (n := n) ready
  have prep := PhysicalRefutationMasks.prepare_paid A graph
  obtain ⟨value,fee⟩ := AddressedGraphRelaxation.table_refines A graph read
  unfold verifyPhysicalGraphUsing verifyPhysicalMassesUsing verifyPhysicalMassesWithTable
    verifyPhysicalMassesWithTableAndFinish verifyPhysicalMassesWithTableAndChecks
  dsimp only
  dsimp only [read] at value fee
  rw [value]
  constructor
  · rfl
  · unfold physicalGraphBudget
    rw [PhysicalRefutationMasks.prepCost_nat,PhysicalRefutationMasks.readCost_nat]
    omega

private def predecessorOnGraphCache {n : Nat} (A : Adjacency n) (D : List (RationalExactEdgeOracle.Edge n))
    (p : Packet n) (suffix : Bits) (read : BinaryFractionalWalkOracle.Cost n)
    (cache : Vector PhysicalCertificateMaskReads.CachedMask 1) : Bool × Nat :=
  let prices := AddressedRefutationPrices.prepare p.prices suffix
  let lower := MeasuredFactorRefutation.checkPhysicalWeightsFrom A D (p.factor-1)
    (AddressedRefutationPrices.observe prices) read p.tree suffix cache
  (lower.1,prices.operations+lower.2+4)

private def finishOnGraphCache {n : Nat} (A : Adjacency n) (D : List (RationalExactEdgeOracle.Edge n))
    (p : Packet n) (suffix : Bits) (read : BinaryFractionalWalkOracle.Cost n)
    (cache : Vector PhysicalCertificateMaskReads.CachedMask 1) (upper : Bool × Nat) : Bool × Nat :=
  finish upper p.factor fun _ => predecessorOnGraphCache A D p suffix read cache

private theorem finishOnGraphCache_refines {n : Nat} (A : Adjacency n) (D : List (RationalExactEdgeOracle.Edge n))
    (p : Packet n) (suffix : Bits) (read : BinaryFractionalWalkOracle.Cost n) (upper : Bool × Nat) :
    (finishOnGraphCache A D p suffix read (PhysicalRefutationMasks.prepare A suffix).1 upper).1 =
      (finishOnDemands A D p suffix read upper).1 ∧
    (finishOnGraphCache A D p suffix read (PhysicalRefutationMasks.prepare A suffix).1 upper).2 ≤
      (finishOnDemands A D p suffix read upper).2+MeasuredFactorRefutation.sharedAllowedCost n := by
  let prices := AddressedRefutationPrices.prepare p.prices suffix
  let price := AddressedRefutationPrices.observe (n := n) prices
  obtain ⟨same,paid⟩ := MeasuredFactorRefutation.checkPhysicalWeightsFrom_refines
    A D (p.factor-1) price read p.tree suffix
  unfold finishOnGraphCache predecessorOnGraphCache finishOnDemands predecessorOnDemands
  apply finish_lower
  · exact same
  · dsimp only
    dsimp only [price,prices] at paid
    omega

/-- One immutable graph cache serves the distance recurrence and the positive
predecessor branch's price selection and initial allowed state. -/
def verifySharedGraphUsing {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (p : Packet n) (suffix : Bits) : Bool × Nat :=
  let cache := PhysicalRefutationMasks.prepare A suffix
  let read := AddressedRefutationPrices.observe (n := n) ready
  let table := AddressedGraphRelaxation.table cache.1 read
  let result := verifyPhysicalMassesWithTableAndFinish A ready table p suffix
    (fun D => finishOnGraphCache A D p suffix read cache.1)
  (result.1,result.2+cache.2+4)

def sharedGraphBudget {R : Type*} [Semiring R] (n : R) : R :=
  physicalGraphBudget n + MeasuredFactorRefutation.sharedAllowedCost n

theorem sharedGraphBudget_eval (n : Polynomial Nat) (span : Nat) :
    (sharedGraphBudget n).eval span = sharedGraphBudget (n.eval span) := by
  simp only [sharedGraphBudget,physicalGraphBudget_eval,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_one,MeasuredFactorRefutation.sharedAllowedCost,
    PhysicalRefutationMasks.readCost_eval]

theorem sharedGraphBudget_mono {n cap : Nat} (fit : n ≤ cap) : sharedGraphBudget n ≤ sharedGraphBudget cap := by
  have shared := PhysicalRefutationMasks.readCost_mono fit
  unfold sharedGraphBudget MeasuredFactorRefutation.sharedAllowedCost
  exact Nat.add_le_add (physicalGraphBudget_mono fit)
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul fit fit) (Nat.add_le_add_right shared 3)) 1)

set_option maxHeartbeats 1000000 in
theorem verifySharedGraphUsing_refines {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (p : Packet n) (suffix : Bits) :
    (verifySharedGraphUsing A ready p suffix).1 = (verifyPhysicalMassesUsing A ready p suffix).1 ∧
    (verifySharedGraphUsing A ready p suffix).2 ≤
      (verifyPhysicalMassesUsing A ready p suffix).2+sharedGraphBudget n := by
  let read := AddressedRefutationPrices.observe (n := n) ready
  let table := AddressedCertificateDistances.table A read
  let fields := AddressedFractionFieldCache.prepare (massFields p) suffix
  let D := (demandsPrepared table.1).1
  let upper := MeasuredUpperCertificateGuard.checkPhysicalWeightsAndMassesOn A D p.factor
    (fun i => (p.upper.get i).1) suffix read (AddressedFractionFieldCache.observe fields)
  obtain ⟨value,fee⟩ := AddressedGraphRelaxation.table_refines A suffix read
  have setup := PhysicalRefutationMasks.prepare_paid A suffix
  have finish := finishOnGraphCache_refines A D p suffix read upper
  unfold verifySharedGraphUsing verifyPhysicalMassesUsing verifyPhysicalMassesWithTable
    verifyPhysicalMassesWithTableAndFinish verifyPhysicalMassesWithTableAndChecks
  dsimp only
  dsimp only [read] at value fee
  rw [value]
  constructor
  · exact finish.1
  · have spent := finish.2
    dsimp only [upper,D,table,read,fields] at spent
    unfold sharedGraphBudget physicalGraphBudget
    rw [PhysicalRefutationMasks.prepCost_nat,PhysicalRefutationMasks.readCost_nat]
    omega

private def verifyCachedUpperWith {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (p : Packet n) (suffix : Bits)
    (checkBelow : List (RationalExactEdgeOracle.Edge n) → BinaryFractionalWalkOracle.Cost n →
      Vector PhysicalCertificateMaskReads.CachedMask 1 → Bool × Nat) : Bool × Nat :=
  let cache := PhysicalRefutationMasks.prepare A suffix
  let read := AddressedRefutationPrices.observe (n := n) ready
  let graphRead := PhysicalRefutationMasks.read (n := n) cache.1
  let table := AddressedGraphRelaxation.table cache.1 read
  let result := verifyPhysicalMassesWithTableAndChecks ready table p suffix
    (fun D weight mass => MeasuredUpperCertificateGuard.checkPhysicalFromFlagsOn D p.factor
      (fun i => (p.upper.get i).1) suffix graphRead weight mass)
    (fun D upper => finish upper p.factor fun _ => checkBelow D read cache.1)
  (result.1,result.2+cache.2+4)

/-- Direct upper incidence and residual closure use the same graph mask as
distance relaxation and predecessor checking. -/
def verifyCachedUpperUsing {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (p : Packet n) (suffix : Bits) : Bool × Nat :=
  verifyCachedUpperWith A ready p suffix (fun D read cache => predecessorOnGraphCache A D p suffix read cache)

private def oneSupportFlagBudget {R : Type*} [Semiring R] (n : R) : R :=
  let slots := n*n
  let width := slots+1
  let read := AddressedVectorRead.budget (AddressedVectorSetup.heapBudget slots width 1) width
  (1*(PhysicalCertificateMaskReads.checkedEdgeIndexCost n+3)+2)+1*(read+8)+8+4

private theorem oneSupportFlagBudget_nat (n : Nat) :
    oneSupportFlagBudget n = PhysicalCertificateMaskReads.lookupBudget n 1+4 := by
  simp only [oneSupportFlagBudget,PhysicalCertificateMaskReads.lookupBudget,
    PhysicalCertificateMaskReads.checkedEdgeIndexCost_nat]

private theorem oneSupportFlagBudget_eval (n : Polynomial Nat) (span : Nat) :
    (oneSupportFlagBudget n).eval span = oneSupportFlagBudget (n.eval span) := by
  simp only [oneSupportFlagBudget,AddressedVectorRead.budget_eval,AddressedVectorSetup.heapBudget,
    PhysicalCertificateMaskReads.checkedEdgeIndexCost_eval,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_ofNat]

private theorem oneSupportFlagBudget_mono {n cap : Nat} (fit : n ≤ cap) :
    oneSupportFlagBudget n ≤ oneSupportFlagBudget cap := by
  have indices := PhysicalCertificateMaskReads.checkedEdgeIndexCost_mono fit
  unfold oneSupportFlagBudget AddressedVectorRead.budget AddressedVectorSetup.heapBudget
  dsimp only [AddressedVectorSetup.heapBudget,AddressedVectorRead.keyBudget]
  gcongr

def cachedUpperCost {R : Type*} [Semiring R] (n supports : R) : R :=
  supports*MeasuredUpperCertificateGuard.cachedCutBudget n (PhysicalRefutationMasks.readCost n)
    (oneSupportFlagBudget n)

private theorem cachedCutBudget_eval (n a b : Polynomial Nat) (span : Nat) :
    (MeasuredUpperCertificateGuard.cachedCutBudget n a b).eval span =
      MeasuredUpperCertificateGuard.cachedCutBudget (n.eval span) (a.eval span) (b.eval span) := by
  simp [MeasuredUpperCertificateGuard.cachedCutBudget,MeasuredDirectDemandClosure.residualReadBudget,
    MeasuredDirectDemandMask.tableBudget,BinaryArrayBatch.childCeiling]

theorem cachedUpperCost_eval (n supports : Polynomial Nat) (span : Nat) :
    (cachedUpperCost n supports).eval span = cachedUpperCost (n.eval span) (supports.eval span) := by
  simp only [cachedUpperCost,Polynomial.eval_mul,cachedCutBudget_eval,PhysicalRefutationMasks.readCost_eval,
    oneSupportFlagBudget_eval]

private theorem cachedCutBudget_mono {n m a b c d : Nat}
    (dims : n ≤ m) (graphFee : a ≤ b) (cutFee : c ≤ d) :
    MeasuredUpperCertificateGuard.cachedCutBudget n a c ≤ MeasuredUpperCertificateGuard.cachedCutBudget m b d := by
  unfold MeasuredUpperCertificateGuard.cachedCutBudget MeasuredDirectDemandClosure.residualReadBudget
    MeasuredDirectDemandMask.tableBudget BinaryArrayBatch.childCeiling
  gcongr

theorem cachedUpperCost_mono {n dim supports limit : Nat} (dims : n ≤ dim) (count : supports ≤ limit) :
    cachedUpperCost n supports ≤ cachedUpperCost dim limit := by
  unfold cachedUpperCost
  exact Nat.mul_le_mul count
    (cachedCutBudget_mono dims (PhysicalRefutationMasks.readCost_mono dims) (oneSupportFlagBudget_mono dims))

set_option maxHeartbeats 1000000 in
theorem verifyCachedUpperUsing_refines {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (p : Packet n) (suffix : Bits) :
    (verifyCachedUpperUsing A ready p suffix).1 = (verifySharedGraphUsing A ready p suffix).1 ∧
    (verifyCachedUpperUsing A ready p suffix).2 ≤
      (verifySharedGraphUsing A ready p suffix).2+cachedUpperCost n p.upper.length := by
  let cache := (PhysicalRefutationMasks.prepare A suffix).1
  let read := AddressedRefutationPrices.observe (n := n) ready
  let graphRead := PhysicalRefutationMasks.read (n := n) cache
  let table := AddressedGraphRelaxation.table cache read
  let fields := AddressedFractionFieldCache.prepare (massFields p) suffix
  let D := (demandsPrepared table.1).1
  have flag (e : RationalExactEdgeOracle.Edge n) : (graphRead e).1 = A[e.1.val][e.2.val] :=
    (PhysicalRefutationMasks.read_spec A suffix e).1
  have paid (e : RationalExactEdgeOracle.Edge n) : (graphRead e).2 ≤ PhysicalRefutationMasks.readBudget n :=
    (PhysicalRefutationMasks.read_spec A suffix e).2
  have upper := MeasuredUpperCertificateGuard.checkPhysicalFromFlagsOn_refines A D p.factor
    (fun i => (p.upper.get i).1) suffix graphRead read (AddressedFractionFieldCache.observe fields) flag paid
  have agreed := finish_refines (k := p.factor) (fun _ => predecessorOnGraphCache A D p suffix read cache)
    upper.1 upper.2
  unfold verifyCachedUpperUsing verifyCachedUpperWith verifySharedGraphUsing verifyPhysicalMassesWithTableAndFinish
    verifyPhysicalMassesWithTableAndChecks finishOnGraphCache
  dsimp only
  constructor
  · exact agreed.1
  · have spent := agreed.2
    dsimp only [read,graphRead,cache,table,fields,D] at spent
    unfold cachedUpperCost
    rw [PhysicalRefutationMasks.readCost_nat,oneSupportFlagBudget_nat]
    omega

private def predecessorWithCacheClosure {n : Nat} (D : List (RationalExactEdgeOracle.Edge n))
    (p : Packet n) (suffix : Bits) (read : BinaryFractionalWalkOracle.Cost n)
    (cache : Vector PhysicalCertificateMaskReads.CachedMask 1) : Bool × Nat :=
  let prices := AddressedRefutationPrices.prepare p.prices suffix
  let lower := MeasuredFactorRefutation.checkPhysicalWeightsWithCachedClosureFrom D (p.factor-1)
    (AddressedRefutationPrices.observe prices) read p.tree suffix cache
  (lower.1,prices.operations+lower.2+4)

private theorem predecessorWithCacheClosure_refines {n : Nat} (A : Adjacency n)
    (D : List (RationalExactEdgeOracle.Edge n)) (p : Packet n) (suffix : Bits) (read : BinaryFractionalWalkOracle.Cost n) :
    let cache := (PhysicalRefutationMasks.prepare A suffix).1
    (predecessorWithCacheClosure D p suffix read cache).1 = (predecessorOnGraphCache A D p suffix read cache).1 ∧
    (predecessorWithCacheClosure D p suffix read cache).2 ≤ (predecessorOnGraphCache A D p suffix read cache).2+
      nodeCount p.tree*MeasuredFactorRefutation.predecessorClosureCost n := by
  let prices := AddressedRefutationPrices.prepare p.prices suffix
  let price := AddressedRefutationPrices.observe (n := n) prices
  obtain ⟨same,fee⟩ := MeasuredFactorRefutation.checkPhysicalWeightsWithCachedClosureFrom_refines
    A D (p.factor-1) price read p.tree suffix
  constructor
  · exact same
  · unfold predecessorWithCacheClosure predecessorOnGraphCache
    dsimp only
    dsimp only [prices,price] at fee
    omega

def verifyCachedBothUsing {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (p : Packet n) (suffix : Bits) : Bool × Nat :=
  verifyCachedUpperWith A ready p suffix (fun D read cache => predecessorWithCacheClosure D p suffix read cache)

def cachedPredecessorBudget {R : Type*} [Semiring R] (n nodes : R) : R :=
  nodes*MeasuredFactorRefutation.predecessorClosureCost n

theorem cachedPredecessorBudget_eval (n nodes : Polynomial Nat) (span : Nat) :
    (cachedPredecessorBudget n nodes).eval span = cachedPredecessorBudget (n.eval span) (nodes.eval span) := by
  simp [cachedPredecessorBudget,MeasuredFactorRefutation.predecessorClosureCost,
    MeasuredDirectDemandClosure.residualReadBudget,MeasuredDirectDemandMask.tableBudget,
    BinaryArrayBatch.childCeiling,PhysicalRefutationMasks.readCost_eval]

theorem cachedPredecessorBudget_mono {n dim nodes limit : Nat} (dims : n ≤ dim) (count : nodes ≤ limit) :
    cachedPredecessorBudget n nodes ≤ cachedPredecessorBudget dim limit := by
  have reads := PhysicalRefutationMasks.readCost_mono dims
  unfold cachedPredecessorBudget MeasuredFactorRefutation.predecessorClosureCost
    MeasuredDirectDemandClosure.residualReadBudget MeasuredDirectDemandMask.tableBudget BinaryArrayBatch.childCeiling
  gcongr

theorem verifyCachedBothUsing_refines {n : Nat} (A : Adjacency n) (ready : AddressedRefutationPrices.Prepared)
    (p : Packet n) (suffix : Bits) :
    (verifyCachedBothUsing A ready p suffix).1 = (verifyCachedUpperUsing A ready p suffix).1 ∧
    (verifyCachedBothUsing A ready p suffix).2 ≤
      (verifyCachedUpperUsing A ready p suffix).2+cachedPredecessorBudget n (nodeCount p.tree) := by
  let cache := (PhysicalRefutationMasks.prepare A suffix).1
  let read := AddressedRefutationPrices.observe (n := n) ready
  let graphRead := PhysicalRefutationMasks.read (n := n) cache
  let table := AddressedGraphRelaxation.table cache read
  let fields := AddressedFractionFieldCache.prepare (massFields p) suffix
  let D := (demandsPrepared table.1).1
  let upper := MeasuredUpperCertificateGuard.checkPhysicalFromFlagsOn D p.factor (fun i => (p.upper.get i).1)
    suffix graphRead read (AddressedFractionFieldCache.observe fields)
  obtain ⟨value,fee⟩ := predecessorWithCacheClosure_refines A D p suffix read
  have finished := finish_lower (upper := upper) (k := p.factor)
    (new := fun _ => predecessorWithCacheClosure D p suffix read cache)
    (old := fun _ => predecessorOnGraphCache A D p suffix read cache) value fee
  unfold verifyCachedBothUsing verifyCachedUpperUsing verifyCachedUpperWith verifyPhysicalMassesWithTableAndChecks
  dsimp only
  constructor
  · exact finished.1
  · have paid := finished.2
    dsimp only [D,upper,graphRead,table,fields,cache,read] at paid
    unfold cachedPredecessorBudget
    omega

end DirectedFlowCutGap.PackedUpperCertificateWire
