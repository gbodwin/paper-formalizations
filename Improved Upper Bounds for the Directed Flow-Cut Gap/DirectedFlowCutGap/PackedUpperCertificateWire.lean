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

end DirectedFlowCutGap.PackedUpperCertificateWire
