import DirectedFlowCutGap.LeastFactorCertificateWire

/-! A source-size polynomial for recorded certificate verification.
The accepted model counts the specified framing, assembly and checker fees. -/
namespace DirectedFlowCutGap.LeastCertificatePolynomialBound

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire

private def sumBound {R : Type*} [Semiring R] (rows width : R) : R :=
  rows*(2048*((rows+1)*(width+1)+1)^2+4)+1

private def graphDecode {R : Type*} [Semiring R] (n span : R) : R :=
  (35*span+39+(3*(span*(128*(span+1)^2+5)+1)+16*(3*span+1))) +
    (20*n*n+12*n+8)+5

private def column {R : Type*} [Semiring R] (n width : R) : R :=
  n*(n*((n+1)*(2+4096*(n*(width+2)+1+width+3)^2+64)+17)+1+6)+8+
    n*((n+1)*(2048*(n*(width+2)+2)^2+12)+1)+n+1

private def structural {R : Type*} [Semiring R] (n records width : R) : R :=
  (n*column n width+n+1) +
    (n*n*(2048*(n*(width+2)+2)^2+7)+1) +
    records*(n*n*40 + MeasuredDirectDemandClosure.packedChecksBudget n (n*n) + 4)+4

private def scalar {R : Type*} [Semiring R] (n records width : R) : R :=
  (sumBound records width+2*(2048*(records*(width+1)+2)^2)+8) +
    n*n*(sumBound records width+2048*(width+1)^2+2048*(records*(width+1)+2*width+3)^2+8)

private def lower {R : Type*} [Semiring R] (n width nodes : R) : R :=
  let compareWidth := width+(n*n*(2*width+2)+1)+1
  (n*column n width+n+1)+(n*n*(2048*(n*(width+2)+2)^2+7)+1)+
    (n*n*(2048*(width+1)^2)+sumBound (n*n) (2*width+1)+2048*(compareWidth+1)^2+4)+
    nodes*(sumBound (n*n) width+2048*(compareWidth+1)^2+
      MeasuredDirectDemandClosure.packedChecksBudget n (n*n)+4)+4

private def assembly {R : Type*} [Semiring R] (n span : R) : R :=
  16*(span+1)^2 + (span*(12*(2*span+1)+n*n+11)+1) +
    2*(span*(32*(span+1)^2+5)+1) + 16*(3*span+1)

private def parser {R : Type*} [Semiring R] (n graph cert : R) : R :=
  graphDecode n graph + (35*cert+34+(96*(n+1)*cert+2))

private def checked {R : Type*} [Semiring R] (n support width cert : R) : R :=
  scalar n support width+structural n support width+lower n width cert+4

private def total {R : Type*} [Semiring R] (n support graph cert width : R) : R :=
  parser n graph cert+assembly n cert+checked n support width cert

private theorem checked_eq (n support width cert : Nat) :
    checked n support width cert = checkSourceBudget n support width cert := by
  rfl

private theorem framing_le (n graph cert : Nat) :
    framingSourceBudget n graph cert ≤ parser n graph cert := by
  have sizes : n.bits.length ≤ n := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact Nat.lt_two_pow_self
  unfold framingSourceBudget parser graphDecode RefutationTreeWire.parserRate
  change MeasuredRescaleWire.unpackBudget n graph + (35*cert+34+(96*(n.bits.length+1)*cert+2)) ≤
    MeasuredRescaleWire.unpackBudget n graph + (35*cert+34+(96*(n+1)*cert+2))
  gcongr

private theorem monotone_to (n support graph cert width cap : Nat)
    (vertex : n ≤ cap) (rows : support ≤ cap) (g : graph ≤ cap) (c : cert ≤ cap) (w : width ≤ cap) :
    total n support graph cert width ≤ total cap cap cap cap cap := by
  have counted : n*n ≤ cap*cap := Nat.mul_le_mul vertex vertex
  have packed : MeasuredDirectDemandClosure.packedChecksBudget n (n*n) ≤
      MeasuredDirectDemandClosure.packedChecksBudget cap (cap*cap) :=
    MeasuredDirectDemandClosure.packedChecksBudget_mono vertex counted
  unfold total parser graphDecode assembly checked scalar structural lower column sumBound
  dsimp only
  gcongr

/-- One polynomial in graph bits plus certificate bits plus one. -/
noncomputable def budgetPolynomial : Polynomial Nat :=
  total Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X

theorem budgetPolynomial_eval (span : Nat) :
    budgetPolynomial.eval span = total span span span span span := by
  simp [budgetPolynomial,total,parser,graphDecode,assembly,checked,scalar,structural,lower,column,sumBound,
    MeasuredDirectDemandClosure.packedChecksBudget_eval]

theorem recorded_polynomial {n : Nat} {A : Adjacency n} {w : Weights n}
    {graph certificate suffix : Bits} {factor fee framing : Nat} {accepted : Bool}
    (decoded : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩)
    (outcome : runAssemblyRecorded graph certificate = (some (factor,(accepted,fee),suffix),framing)) :
    framing+fee ≤ budgetPolynomial.eval (graph.length+certificate.length+1) := by
  obtain ⟨p,_,_,dimension,records,work⟩ := runAssemblyRecorded_source_paid decoded outcome
  let span := graph.length+certificate.length+1
  have typed :
      framing+fee ≤ total n p.upper.length graph.length certificate.length span := by
    apply work.trans
    unfold total
    rw [checked_eq]
    exact Nat.add_le_add_right (Nat.add_le_add_right (framing_le n _ _) _) _
  rw [budgetPolynomial_eval]
  exact typed.trans (monotone_to _ _ _ _ _ _ (dimension.trans (by omega))
    (records.trans (by omega)) (by omega) (by omega) le_rfl)

/-- Add the parser and checker fees. A malformed input never reaches checking. -/
def recordedFee (result : Option Outcome × Nat) : Nat :=
  result.2 + (result.1.map (fun out => out.2.1.2)).getD 0

private theorem outer_paid {n : Nat} {A : Adjacency n} {w : Weights n} {graph certificate : Bits}
    (decoded : MeasuredRescaleWire.unpack graph = some ⟨n,A,w⟩) :
    (runAssemblyRecorded graph certificate).2 ≤ framingSourceBudget n graph.length certificate.length +
      assemblySourceBudget n certificate.length := by
  have found := (MeasuredRescaleWire.unpackPaid_value graph).trans decoded
  have graphFee := MeasuredRescaleWire.unpackPaid_paid graph
  rw [MeasuredRescaleWire.unpackPaid_value,decoded] at graphFee
  change (MeasuredRescaleWire.unpackPaid graph).2 ≤ MeasuredRescaleWire.unpackBudget n graph.length at graphFee
  have parsed := parseAssemblyRecorded_paid (n := n) certificate
  have framed := parseTreeRecorded_paid (n := n) certificate
  unfold runAssemblyRecorded framingSourceBudget
  simp only [found]
  omega

theorem recorded_polynomial_all (graph certificate : Bits) :
    recordedFee (runAssemblyRecorded graph certificate) ≤
      budgetPolynomial.eval (graph.length+certificate.length+1) := by
  let span := graph.length+certificate.length+1
  cases decoded : MeasuredRescaleWire.unpack graph with
  | none =>
    have found := (MeasuredRescaleWire.unpackPaid_value graph).trans decoded
    have graphFee := MeasuredRescaleWire.unpackPaid_paid graph
    rw [MeasuredRescaleWire.unpackPaid_value,decoded] at graphFee
    have single : recordedFee (runAssemblyRecorded graph certificate) ≤ graphDecode 0 graph.length := by
      change recordedFee (runAssemblyRecorded graph certificate) ≤ MeasuredRescaleWire.unpackBudget 0 graph.length
      simpa only [runAssemblyRecorded,found,recordedFee,Option.map_none,Option.getD_none,Nat.add_zero] using graphFee
    have widen : graphDecode 0 graph.length ≤ total 0 0 graph.length certificate.length span := by
      unfold total parser
      omega
    rw [budgetPolynomial_eval]
    exact single.trans (widen.trans (monotone_to _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _)
      (by omega) (by omega) le_rfl))
  | some data =>
    obtain ⟨n,A,w⟩ := data
    let completed := runAssemblyRecorded graph certificate
    cases observed : completed.1 with
    | none =>
      have fee : recordedFee completed = completed.2 := by simp [recordedFee,observed]
      have framing := outer_paid (certificate := certificate) decoded
      have widen := framing.trans (Nat.add_le_add_right (framing_le n _ _) _)
      have typed : recordedFee completed ≤ total n 0 graph.length certificate.length span := by
        rw [fee]
        exact widen.trans (Nat.le_add_right _ _)
      have dimension := (MeasuredRescaleWire.unpack_fields decoded).1
      rw [budgetPolynomial_eval]
      exact typed.trans (monotone_to _ _ _ _ _ _ (dimension.trans (by omega))
        (Nat.zero_le _) (by omega) (by omega) le_rfl)
    | some out =>
      obtain ⟨factor,⟨accepted,fee⟩,suffix⟩ := out
      have pair : runAssemblyRecorded graph certificate =
          (some (factor,(accepted,fee),suffix),completed.2) :=
        Prod.ext observed rfl
      change recordedFee completed ≤ _
      simpa only [recordedFee,observed,Option.map_some,Option.getD_some]
        using recorded_polynomial decoded pair

end DirectedFlowCutGap.LeastCertificatePolynomialBound
