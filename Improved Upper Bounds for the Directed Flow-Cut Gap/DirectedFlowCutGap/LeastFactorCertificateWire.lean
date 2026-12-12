import DirectedFlowCutGap.RefutationTreeWire
import DirectedFlowCutGap.MeasuredRescaleWire
import DirectedFlowCutGap.ChargedSourceTables
import DirectedFlowCutGap.RationalLeastFactorBuild

open scoped NNRat

/-! Literal upper and lower certificates for a decoded original rational graph. -/
namespace DirectedFlowCutGap.LeastFactorCertificateWire

open BinaryArithmetic (Bits value value_bits)
open BinaryRational (Fraction)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open EdgeFactorRefutation (Proof)
open EncodedVertexInput (Table readTables_prefix
  readMatrixRow readMatrixRow_fields readFraction readFraction_fields mapM_encoded)

structure Packet (n : Nat) where
  factor : Nat
  upper : List (Vector Bool (n*n) × Fraction)
  prices : Vector Fraction (n*n)
  tree : Proof n

private def maskRows {n : Nat} (p : Packet n) : Table :=
  p.upper.map fun entry => (entry.1.toList,[])

private def massRows {n : Nat} (p : Packet n) : Table :=
  p.upper.map fun entry => (entry.2.num,entry.2.den)

def encode {n : Nat} (p : Packet n) : Bits :=
  PackingSourceInput.encode ((p.factor.bits,[]) :: maskRows p) (massRows p)
    (SourcePacking.capacityFields p.prices) ++
    RefutationTreeWire.encode p.tree

private def assemble {n : Nat} (factor : Nat) (masks masses prices : Table) (tree : Proof n) :
    Option (Packet n) := do
  let cuts ← masks.mapM (readMatrixRow (n*n))
  let weights ← masses.mapM readFraction
  let priceList ← prices.mapM readFraction
  if fits : priceList.length = n*n ∧ cuts.length = weights.length then
    some ⟨factor,cuts.zip weights,⟨priceList.toArray,by simpa using fits.1⟩,tree⟩
  else none

def parseRecorded {n : Nat} (source : Bits) : Option (Packet n × Bits) × Nat :=
  let tables := ChargedSourceTables.tables source
  let decoded := do
    let (headerAndMasks,masses,prices,afterPrices) ← tables.1
    let (level,[]) :: masks := headerAndMasks | none
    let (tree,suffix) ← RefutationTreeWire.parse afterPrices
    let packet ← assemble (value level) masks masses prices tree
    pure (packet,suffix)
  (decoded,tables.2)

def parse {n : Nat} (source : Bits) : Option (Packet n × Bits) :=
  (parseRecorded source).1

theorem parseRecorded_tables_paid {n : Nat} (source : Bits) :
    (parseRecorded (n := n) source).2 ≤ 35*source.length+34 :=
  ChargedSourceTables.tables_paid source

private theorem zip_projections {C R : Type} (xs : List (C × R)) :
    (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp [ih]

private theorem assemble_fields {n : Nat} (p : Packet n) :
    assemble p.factor (maskRows p) (massRows p) (SourcePacking.capacityFields p.prices) p.tree = some p := by
  have masks : (maskRows p).mapM (readMatrixRow (n*n)) = some (p.upper.map Prod.fst) := by
    simpa only [maskRows,List.map_map,Function.comp_def] using
      mapM_encoded (fun row : Vector Bool (n*n) => (row.toList,[]))
        (readMatrixRow (n*n)) (p.upper.map Prod.fst) readMatrixRow_fields
  have masses : (massRows p).mapM readFraction = some (p.upper.map Prod.snd) := by
    simpa only [massRows,List.map_map,Function.comp_def] using
      mapM_encoded (fun q : Fraction => (q.num,q.den)) readFraction
        (p.upper.map Prod.snd) readFraction_fields
  have prices : (SourcePacking.capacityFields p.prices).mapM readFraction = some p.prices.toList :=
    mapM_encoded (fun q : Fraction => (q.num,q.den)) readFraction p.prices.toList readFraction_fields
  simp [assemble,masks,masses,prices,zip_projections]
  cases p with
  | mk factor upper storedPrices tree =>
    cases storedPrices
    simp

theorem parse_prefix {n : Nat} (p : Packet n) (suffix : Bits) :
    parse (encode p ++ suffix) = some (p,suffix) := by
  simp [parse,parseRecorded,encode,List.append_assoc,ChargedSourceTables.tables_value,
    readTables_prefix,value_bits,RefutationTreeWire.parse_prefix,assemble_fields]

def cutOfMask {n : Nat} (mask : Vector Bool (n*n)) : Finset (Edge n) :=
  Finset.univ.filter fun e => mask[(finProdFinEquiv e).val]

def verify {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) : Bool × Nat :=
  MeasuredFactorRefutation.checkLeast A w p.factor
    (fun i => cutOfMask (p.upper.get i).1) (fun i => (p.upper.get i).2)
    (fun e => p.prices[(finProdFinEquiv e).val]) p.tree

theorem verify_sound {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n)
    (accepted : (verify A w p).1 = true) : RationalInstanceEdgeFactor.least A w = p.factor :=
  MeasuredFactorRefutation.checkLeast_sound A w p.factor _ _ _ p.tree accepted

abbrev Outcome := Nat × (Bool × Nat) × Bits

/-- Parse the graph and certificate, recording graph decoding and certificate table framing. -/
def runRecorded (graphSource certificateSource : Bits) : Option Outcome × Nat :=
  let graph := MeasuredRescaleWire.unpackPaid graphSource
  match graph.1 with
  | none => (none,graph.2)
  | some ⟨n,A,w⟩ =>
    let certificate := parseRecorded (n := n) certificateSource
    (certificate.1.map fun (p,suffix) => (p.factor,verify A w p,suffix),graph.2+certificate.2)

def run (graphSource certificateSource : Bits) : Option Outcome :=
  (runRecorded graphSource certificateSource).1

private theorem run_value (graphSource certificateSource : Bits) :
    run graphSource certificateSource = (do
      let ⟨n,A,w⟩ ← MeasuredRescaleWire.unpack graphSource
      let (packet,suffix) ← parse (n := n) certificateSource
      pure (packet.factor,verify A w packet,suffix)) := by
  rw [← MeasuredRescaleWire.unpackPaid_value]
  cases found : (MeasuredRescaleWire.unpackPaid graphSource).1 with
  | none => simp [run,runRecorded,found]
  | some info =>
    obtain ⟨n,A,w⟩ := info
    cases got : (parseRecorded (n := n) certificateSource).1 with
    | none => simp [run,runRecorded,found,parse,got]
    | some packet =>
      obtain ⟨p,suffix⟩ := packet
      simp [run,runRecorded,found,parse,got]

theorem runRecorded_framing_paid (graphSource certificateSource : Bits) :
    (runRecorded graphSource certificateSource).2 ≤
      (MeasuredRescaleWire.unpackPaid graphSource).2 + (35*certificateSource.length+34) := by
  cases found : (MeasuredRescaleWire.unpackPaid graphSource).1 with
  | none => simp [runRecorded,found]
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    simpa only [runRecorded,found] using
      Nat.add_le_add_left (parseRecorded_tables_paid (n := n) certificateSource)
        (MeasuredRescaleWire.unpackPaid graphSource).2

theorem run_encode {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (suffix : Bits) :
    run (MeasuredRescaleWire.encode A w) (encode p ++ suffix) = some (p.factor,verify A w p,suffix) := by
  rw [run_value,MeasuredRescaleWire.unpack_encode]
  change (parse (encode p ++ suffix)).bind _ = _
  rw [parse_prefix]
  rfl

theorem run_accepted {graphSource certificateSource suffix : Bits} {n factor fee : Nat}
    {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack graphSource = some ⟨n,A,w⟩)
    (accepted : run graphSource certificateSource = some (factor,(true,fee),suffix)) :
    RationalInstanceEdgeFactor.least A w = factor ∧
      ∃ p : Packet n, parse certificateSource = some (p,suffix) ∧ p.factor = factor := by
  rw [run_value,decoded] at accepted
  change (parse (n := n) certificateSource).bind _ = _ at accepted
  obtain ⟨⟨p,rest⟩,parsed,found⟩ := Option.bind_eq_some_iff.mp accepted
  change some (p.factor,verify A w p,rest) = some (factor,(true,fee),suffix) at found
  obtain ⟨level,tail⟩ := Prod.mk.inj (Option.some.inj found)
  obtain ⟨equal,rfl⟩ := Prod.mk.inj tail
  exact ⟨(verify_sound A w p (congrArg Prod.fst equal)).trans level,⟨p,parsed,level⟩⟩

private theorem assemble_tree {n factor : Nat} {masks masses prices : Table}
    {tree : Proof n} {p : Packet n} (read : assemble factor masks masses prices tree = some p) :
    p.tree = tree := by
  unfold assemble at read
  obtain ⟨cuts,_,readMass⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨weights,_,readPrice⟩ := Option.bind_eq_some_iff.mp readMass
  obtain ⟨prices,_,found⟩ := Option.bind_eq_some_iff.mp readPrice
  split at found
  · exact congrArg Packet.tree (Option.some.inj found).symm
  · contradiction

theorem parse_tree_nodes {n : Nat} {source suffix : Bits} {p : Packet n}
    (parsed : parse source = some (p,suffix)) :
    MeasuredFactorRefutation.nodeCount p.tree + suffix.length ≤ source.length := by
  unfold parse parseRecorded at parsed
  obtain ⟨⟨headerAndMasks,masses,prices,afterPrices⟩,tables,rest⟩ := Option.bind_eq_some_iff.mp parsed
  cases headerAndMasks with
  | nil => simp at rest
  | cons header masks =>
    obtain ⟨level,padding⟩ := header
    cases padding with
    | cons b bs => simp at rest
    | nil =>
      dsimp only at rest
      obtain ⟨⟨tree,unread⟩,code,assembling⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨packet,stored,output⟩ := Option.bind_eq_some_iff.mp assembling
      change some (packet,unread) = some (p,suffix) at output
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj output)
      have shape := ChargedSourceTables.tables_wire tables
      have original := assemble_tree stored
      rw [original,shape,List.length_append]
      exact (RefutationTreeWire.parse_nodes code).trans (Nat.le_add_left _ _)

theorem verify_paid {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (B : Nat)
    (positive : 1 ≤ B) (factorFits : p.factor.bits.length ≤ B)
    (predecessorFits : (p.factor-1).bits.length ≤ B)
    (weightFits : ∀ e : Edge n, BinaryRational.StoredBounded w[e.1.val][e.2.val] B)
    (massFit : ∀ i : Fin p.upper.length, BinaryRational.StoredBounded (p.upper.get i).2 B)
    (priceFits : ∀ e : Edge n, BinaryRational.StoredBounded p.prices[(finProdFinEquiv e).val] B) :
    (verify A w p).2 ≤
      BinaryCertificateGuard.scalarBudget n p.upper.length B +
      MeasuredUpperCertificateGuard.structuralBudget n p.upper.length B +
      MeasuredFactorRefutation.budget n B (MeasuredFactorRefutation.nodeCount p.tree) + 4 :=
  MeasuredFactorRefutation.checkLeast_paid A w p.factor _ _ _ _ B positive factorFits predecessorFits
    weightFits massFit priceFits

private def maskOfCut {n : Nat} (cut : Finset (Edge n)) : Vector Bool (n*n) :=
  Vector.ofFn fun i => decide (finProdFinEquiv.symm i ∈ cut)

private theorem cutOfMask_ofCut {n : Nat} (cut : Finset (Edge n)) :
    cutOfMask (maskOfCut cut) = cut := by
  ext e
  simp only [cutOfMask,Finset.mem_filter,Finset.mem_univ,true_and,maskOfCut,Vector.getElem_ofFn,
    decide_eq_true_eq]
  change finProdFinEquiv.symm (finProdFinEquiv e) ∈ cut ↔ _
  rw [Equiv.symm_apply_apply]

private def stored (q : ℚ) : Fraction :=
  let r : ℚ≥0 := ⟨max q 0,le_max_right _ _⟩
  ⟨r.num.bits,r.den.bits,by simpa only [value_bits] using r.den_pos⟩

private theorem stored_value (q : ℚ) : BinaryCertificateGuard.massValue (stored q) = max q 0 := by
  let r : ℚ≥0 := ⟨max q 0,le_max_right _ _⟩
  have code : BinaryRational.decode (stored q) = RawNonnegativeRational.Code.ofNNRat r := by
    have fields {a b : RawNonnegativeRational.Code} (num : a.num = b.num) (den : a.den = b.den) : a = b := by
      cases a
      cases b
      simp_all
    apply fields
    · exact value_bits r.num
    · exact value_bits r.den
  change FractionalCoverRawCore.rational (BinaryRational.decode (stored q)) = _
  rw [code]
  change ((RawNonnegativeRational.Code.ofNNRat r).value : ℚ) = _
  rw [RawNonnegativeRational.Code.value_ofNNRat]
  rfl

private def ofParts {n s : Nat} (k : Nat) (cuts : Fin s → Finset (Edge n))
    (masses : Fin s → ℚ) (prices : Edge n → ℚ) (tree : Proof n) : Packet n :=
  ⟨k,List.ofFn (fun i => (maskOfCut (cuts i),stored (masses i))),
    Vector.ofFn (fun i => stored (prices (finProdFinEquiv.symm i))),tree⟩

private theorem verify_parts {n s : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (cuts : Fin s → Finset (Edge n)) (masses : Fin s → ℚ) (prices : Edge n → ℚ) (tree : Proof n) :
    (verify A w (ofParts k cuts masses prices tree)).1 =
      EdgeFactorRefutation.checkLeast A w k cuts (fun i => max (masses i) 0)
        (fun e => max (prices e) 0) tree := by
  have priceValue (e : Edge n) :
      BinaryCertificateGuard.massValue ((ofParts k cuts masses prices tree).prices[(finProdFinEquiv e).val]) =
        max (prices e) 0 := by
    simp only [ofParts,Vector.getElem_ofFn,stored_value]
    change max (prices (finProdFinEquiv.symm (finProdFinEquiv e))) 0 = _
    rw [Equiv.symm_apply_apply]
  have transport (z : Nat) (equal : z = s) :
      EdgeFactorRefutation.checkLeast A w k (fun i : Fin z => cuts (Fin.cast equal i))
        (fun i => max (masses (Fin.cast equal i)) 0) (fun e => max (prices e) 0) tree =
          EdgeFactorRefutation.checkLeast A w k cuts (fun i => max (masses i) 0)
            (fun e => max (prices e) 0) tree := by
    subst z
    rfl
  simp only [verify,MeasuredFactorRefutation.checkLeast_value,Function.comp_def,priceValue]
  simp only [ofParts,List.get_ofFn,cutOfMask_ofCut,stored_value]
  apply transport

def packetOf {n : Nat} (cert : RationalLeastFactorBuild.Certificate n) : Packet n :=
  match cert.lower with
  | none => ofParts cert.factor cert.upper.cut cert.upper.mass (fun _ => 0) .impossible
  | some (prices,proof) => ofParts cert.factor cert.upper.cut cert.upper.mass prices proof

theorem packetOf_verified {n : Nat} (A : Adjacency n) (w : Weights n)
    (cert : RationalLeastFactorBuild.Certificate n) (checked : cert.check A w = true) :
    (verify A w (packetOf cert)).1 = true := by
  unfold RationalLeastFactorBuild.Certificate.check at checked
  cases lower : cert.lower with
  | none =>
    rw [lower] at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨upper,zero⟩ := checked
    have massValue : (fun i => max (cert.upper.mass i) 0) = cert.upper.mass :=
      funext fun i => max_eq_left ((of_decide_eq_true upper).2.2.1 i)
    change RationalUpperFactorCertificate.check A w cert.factor cert.upper.cut cert.upper.mass = true at upper
    rw [packetOf,lower,verify_parts,massValue,EdgeFactorRefutation.checkLeast,upper,of_decide_eq_true zero]
    rfl
  | some refutation =>
    obtain ⟨prices,proof⟩ := refutation
    rw [lower] at checked
    have original := checked
    simp only [EdgeFactorRefutation.checkLeast,Bool.and_eq_true] at checked
    obtain ⟨upper,below⟩ := checked
    have massValue : (fun i => max (cert.upper.mass i) 0) = cert.upper.mass :=
      funext fun i => max_eq_left ((of_decide_eq_true upper).2.2.1 i)
    by_cases zero : cert.factor = 0
    · rw [packetOf,lower,verify_parts,massValue,EdgeFactorRefutation.checkLeast,upper,zero]
      rfl
    · have predecessor : EdgeFactorRefutation.check A w (cert.factor-1) prices proof = true := by
        simpa [zero] using below
      simp only [EdgeFactorRefutation.check,Bool.and_eq_true] at predecessor
      have priceValue : (fun e => max (prices e) 0) = prices := funext fun e =>
        max_eq_left (of_decide_eq_true predecessor.1 e)
      simpa [packetOf,lower,verify_parts,massValue,priceValue] using original

def generate {n : Nat} (A : Adjacency n) (w : Weights n) : Option Bits :=
  (RationalLeastFactorBuild.build A w).map (fun cert => encode (packetOf cert))

theorem generate_complete {n : Nat} (A : Adjacency n) (w : Weights n) (suffix : Bits) :
    ∃ wire fee, generate A w = some wire ∧
      run (MeasuredRescaleWire.encode A w) (wire++suffix) =
        some (RationalInstanceEdgeFactor.least A w,(true,fee),suffix) := by
  obtain ⟨cert,found⟩ := RationalLeastFactorBuild.build_total A w
  have checked := (RationalLeastFactorBuild.build_spec A w found).1
  have factor : (packetOf cert).factor = RationalInstanceEdgeFactor.least A w := by
    unfold packetOf
    split <;> exact RationalLeastFactorBuild.check_sound A w cert checked
  refine ⟨encode (packetOf cert),(verify A w (packetOf cert)).2,?_,?_⟩
  · simp only [generate,found,Option.map_some]
  · rw [run_encode,factor]
    exact congrArg (fun pass => some (RationalInstanceEdgeFactor.least A w,
      (pass,(verify A w (packetOf cert)).2),suffix)) (packetOf_verified A w cert checked)

def generateSource (source : Bits) : Option Bits := do
  let ⟨_,A,w⟩ ← MeasuredRescaleWire.unpack source
  generate A w

theorem generateSource_complete {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (suffix : Bits) :
    ∃ wire fee, generateSource source = some wire ∧
      run source (wire++suffix) = some (RationalInstanceEdgeFactor.least A w,(true,fee),suffix) := by
  obtain ⟨wire,fee,generated,verified⟩ := generate_complete A w suffix
  refine ⟨wire,fee,?_,?_⟩
  · unfold generateSource
    rw [decoded]
    exact generated
  · rw [run_value,decoded]
    rw [run_value,MeasuredRescaleWire.unpack_encode] at verified
    exact verified

/-- Parse the certificate, recording both table framing and tree decoding work. -/
def parseTreeRecorded {n : Nat} (source : Bits) : Option (Packet n × Bits) × Nat :=
  let tables := ChargedSourceTables.tables source
  match tables.1 with
  | some ((level,[]) :: masks,masses,prices,afterPrices) =>
    let proof := RefutationTreeWire.parsePaid (n := n) afterPrices
    let packet := do
      let (tree,suffix) ← proof.1
      let p ← assemble (value level) masks masses prices tree
      pure (p,suffix)
    (packet,tables.2+proof.2)
  | _ => (none,tables.2)

theorem parseTreeRecorded_value {n : Nat} (source : Bits) :
    (parseTreeRecorded (n := n) source).1 = parse source := by
  cases found : (ChargedSourceTables.tables source).1 with
  | none => simp [parseTreeRecorded,parse,parseRecorded,found]
  | some data =>
    obtain ⟨first,masses,prices,afterPrices⟩ := data
    cases first with
    | nil => simp [parseTreeRecorded,parse,parseRecorded,found]
    | cons header masks =>
      obtain ⟨level,padding⟩ := header
      cases padding <;>
        simp [parseTreeRecorded,parse,parseRecorded,found,RefutationTreeWire.parsePaid_value]

theorem parseTreeRecorded_paid {n : Nat} (source : Bits) :
    (parseTreeRecorded (n := n) source).2 ≤
      35*source.length+34 + (RefutationTreeWire.parserRate n*source.length+2) := by
  have tablesPaid := ChargedSourceTables.tables_paid source
  cases found : (ChargedSourceTables.tables source).1 with
  | none =>
    simp only [parseTreeRecorded,found]
    exact tablesPaid.trans (Nat.le_add_right _ _)
  | some data =>
    obtain ⟨first,masses,prices,afterPrices⟩ := data
    cases first with
    | nil =>
      simp only [parseTreeRecorded,found]
      exact tablesPaid.trans (Nat.le_add_right _ _)
    | cons header masks =>
      obtain ⟨level,padding⟩ := header
      cases padding with
      | cons bit tail =>
        simp only [parseTreeRecorded,found]
        exact tablesPaid.trans (Nat.le_add_right _ _)
      | nil =>
        have rest : afterPrices.length ≤ source.length := by
          rw [ChargedSourceTables.tables_wire found,List.length_append]
          exact Nat.le_add_left _ _
        have tree := (RefutationTreeWire.parsePaid_budget (n := n) afterPrices).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ rest) _)
        simp only [parseTreeRecorded,found]
        exact Nat.add_le_add tablesPaid tree

/-- The outer fee covers graph decoding, certificate table framing and tree parsing.
The returned inner fee is the certificate checker charge. -/
def runTreeRecorded (graphSource certificateSource : Bits) : Option Outcome × Nat :=
  let graph := MeasuredRescaleWire.unpackPaid graphSource
  match graph.1 with
  | none => (none,graph.2)
  | some ⟨n,A,w⟩ =>
    let certificate := parseTreeRecorded (n := n) certificateSource
    (certificate.1.map fun (p,suffix) => (p.factor,verify A w p,suffix),graph.2+certificate.2)

theorem runTreeRecorded_value (graphSource certificateSource : Bits) :
    (runTreeRecorded graphSource certificateSource).1 = run graphSource certificateSource := by
  cases found : (MeasuredRescaleWire.unpackPaid graphSource).1 with
  | none => simp [runTreeRecorded,run,runRecorded,found]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    simp only [runTreeRecorded,run,runRecorded,found,parseTreeRecorded_value,parse]

theorem runTreeRecorded_paid {graphSource certificateSource : Bits} {n : Nat}
    {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack graphSource = some ⟨n,A,w⟩) :
    (runTreeRecorded graphSource certificateSource).2 ≤ (MeasuredRescaleWire.unpackPaid graphSource).2 +
      (35*certificateSource.length+34 + (RefutationTreeWire.parserRate n*certificateSource.length+2)) := by
  have found := (MeasuredRescaleWire.unpackPaid_value graphSource).trans decoded
  simp only [runTreeRecorded,found]
  exact Nat.add_le_add_left (parseTreeRecorded_paid (n := n) certificateSource) _

end DirectedFlowCutGap.LeastFactorCertificateWire
