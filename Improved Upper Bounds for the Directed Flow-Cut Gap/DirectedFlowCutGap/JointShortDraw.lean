import DirectedFlowCutGap.JointShortCertificate
import DirectedFlowCutGap.AddressedRationalCycleWire
import DirectedFlowCutGap.MeasuredRescaleWire

/-! Read a rational graph with no supplied demands, draw from the
joint list, and return the literal mask and untouched suffix.
The tape guarantee includes the default after repeated rejection. -/
namespace DirectedFlowCutGap.JointShortDraw

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open MeasuredRescaleWire (unpack)
open AddressedRationalCycleWire (drawCuts drawCuts_selected drawCuts_enough)
open DefaultFamilySampler (tapeBudget)
open FiniteAmplification (probability)
open ShortListPlay (rounds)
open ExactFlowCutGap (efg clippedWeight)
open ShortFamilyOriginalFactor (factor)
open JointShortCertificate (Certified guarantee)
open JointShortList (Valid Law)

variable {n : ℕ}

def family (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  if n = 0 then [∅] else JointShortList.run A w

theorem valid (A : Adjacency n) (w : Weights n) : Valid A w (family A w) := by
  rw [family]
  split
  · rename_i zero
    subst n
    refine ⟨Nat.zero_lt_one,RationalWeakFamily.edgeRounds_pos ..,?_⟩
    intro X hx
    have eq : X = ∅ := List.mem_singleton.mp hx
    subst X
    exact ⟨Finset.empty_subset _,fun s => Fin.elim0 s⟩
  · rename_i h
    exact (guarantee (Nat.pos_of_ne_zero h) A w).1

def bitsNeeded (source : Bits) : ℕ :=
  match unpack source with
  | none => 0
  | some ⟨_,A,w⟩ => tapeBudget (family A w).length

def draw (source tape : Bits) : Option Bits :=
  match unpack source with
  | none => none
  | some ⟨_,A,w⟩ => (drawCuts (family A w) tape).1

theorem malformed {source : Bits} (bad : unpack source = none) (tape : Bits) :
    draw source tape = none ∧ bitsNeeded source = 0 := by simp [draw,bitsNeeded,bad]

variable {source : Bits} {A : Adjacency n} {w : Weights n}

theorem bits_bound (parsed : unpack source = some ⟨n,A,w⟩) :
    bitsNeeded source ≤ tapeBudget (rounds (2*n)) := by
  have len := (valid A w).2.1
  simp only [bitsNeeded,parsed,tapeBudget,FairBitWords.width]
  have le : (family A w).length.log2 ≤ (rounds (2*n)).log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right len
  exact Nat.mul_le_mul (Nat.add_le_add_right le 1) (Nat.add_le_add_right le 1)

theorem draw_enough (parsed : unpack source = some ⟨n,A,w⟩) (tape : Bits)
    (enough : bitsNeeded source ≤ tape.length) :
    ∃ (X : Finset (Edge n)) (encoded : Bits) (used : ℕ), draw source tape = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded =
        some ⟨n,.cut (DirectDemandWire.mask X),tape.drop used⟩ ∧
      used ≤ bitsNeeded source ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  simp only [bitsNeeded,parsed] at enough
  obtain ⟨pos,_,ok⟩ := valid A w
  obtain ⟨X,out,k,member,hit,read,spent⟩ := drawCuts_enough (family A w) pos tape enough
  obtain ⟨actual,cut⟩ := ok X member
  refine ⟨X,out,k,?_,read,?_,actual,fun s t d => cut s t ((demands_iff A w _).mpr d)⟩
  · simpa only [draw,parsed] using hit
  · simpa only [bitsNeeded,parsed] using spent

noncomputable def deletion (source : Bits) (e : Edge n) : ℝ :=
  probability ((EncodedSolverBits.fairTape (bitsNeeded source)).map
    (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape)))
    (fun out => out.elim False (fun X => e ∈ X))

theorem transfer (parsed : unpack source = some ⟨n,A,w⟩) {a : ℝ}
    (bound : Law A w (8*a)) (e : Edge n) :
    deletion source e ≤ 16*a*(originalWeight A w e : ℝ) := by
  have pos : 0 < n := e.1.pos
  have member := (valid A w).1
  have fair := DefaultFamilySampler.fairTape_event (family A w) member (fun X => e ∈ X)
  rw [RationalWeightedCycleWire.uniform_count _ member e] at fair
  have law := bound e
  rw [show JointShortList.run A w = family A w from (ite_eq_right pos.ne').symm] at law
  simp only [deletion,bitsNeeded,parsed,draw,drawCuts_selected _ member]
  exact fair.trans ((mul_le_mul_of_nonneg_left law (by norm_num)).trans_eq (by ring))

theorem fair (parsed : unpack source = some ⟨n,A,w⟩) (e : Edge n) :
    deletion source e ≤ 16*(efg n (totalEdgeWeight (graph A) (clippedWeight (weights w))) : ℝ)*
      (originalWeight A w e : ℝ) ∧
    (Certified A w → deletion source e ≤ 16*(factor A w : ℝ)*(originalWeight A w e : ℝ)) := by
  have pos : 0 < n := e.1.pos
  have proof := guarantee pos A w
  exact ⟨transfer parsed proof.2.1 e,fun h => transfer parsed (proof.2.2 h) e⟩

end DirectedFlowCutGap.JointShortDraw
