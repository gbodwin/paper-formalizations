import DirectedFlowCutGap.GuardedAlignedEdgeFamily
import DirectedFlowCutGap.AddressedResidualDefaultTapeBudget

/-! Draw from the admitted short family or the existing total fallback, using a
tape budget fixed by the literal input length. -/
namespace DirectedFlowCutGap.GuardedAlignedDefaultDraw

open scoped BigOperators ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalOriginalEdgeDefaultDraw (Result cutOutput)
open GuardedAlignedEdgeFamily (cuts cuts_spec)
open AddressedResidualDefaultTapeBudget (familyBudget tapeBudget)
open AddressedResidualDefaultSampler (BitFrame)
open StoredCorridorCutMask (toCut)
open FiniteAmplification (probability probability_eq_sum)

theorem family_length_le {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (cuts A w).length ≤ familyBudget source.length := by
  cases admitted : GuardedAlignedEdgeFamily.short A w with
  | none =>
    simpa only [cuts, admitted] using AddressedResidualDefaultTapeBudget.cuts_length_le decoded
  | some family =>
    rw [(GuardedAlignedEdgeFamily.cuts_short A w admitted).2]
    have vertices := (MeasuredRescaleWire.unpack_fields decoded).1
    unfold familyBudget
    omega

theorem sampleBits_le {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    DefaultFamilySampler.tapeBudget (cuts A w).length ≤ tapeBudget source.length := by
  have units := family_length_le decoded
  unfold tapeBudget DefaultFamilySampler.tapeBudget FairBitWords.width
  have bitWidth := Nat.add_le_add_right (Nat.log_mono_right (b := 2) units) 1
  simpa only [Nat.log2_eq_log_two] using Nat.mul_le_mul bitWidth bitWidth

def draw (source tape : Bits) : Option (Σ n, Option (Result n)) :=
  (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
    ⟨n,DefaultFamilySampler.draw (cuts A w) (cuts_spec A w).1 tape⟩

theorem draw_good {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    {X : Finset (Edge n)} {defaulted : Bool} {next : EncodedSolverBits.Tape}
    (found : draw source tape = some ⟨n,some ((X,defaulted),next)⟩) : Good A w X := by
  have spec := cuts_spec A w
  have played : DefaultFamilySampler.draw (cuts A w) spec.1 tape = some ((X,defaulted),next) := by
    simpa only [draw, decoded, Option.map_some, Option.some.injEq, Sigma.mk.inj_iff,
      heq_eq_eq, true_and] using found
  exact spec.2.1 X (DefaultFamilySampler.draw_member _ spec.1 played)

theorem draw_enough {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits)
    (enough : tapeBudget source.length ≤ tape.length) :
    ∃ X defaulted used, draw source tape = some ⟨n,some ((X,defaulted),(tape.drop used,used))⟩ ∧
      Good A w X ∧ used ≤ tapeBudget source.length := by
  have fits := sampleBits_le decoded
  have spec := cuts_spec A w
  obtain ⟨X,defaulted,used,played,bounded⟩ :=
    DefaultFamilySampler.draw_enough (cuts A w) spec.1 tape (fits.trans enough)
  have found : draw source tape = some ⟨n,some ((X,defaulted),(tape.drop used,used))⟩ := by
    simp only [draw,decoded,Option.map_some,played]
  exact ⟨X,defaulted,used,found,draw_good decoded found,bounded.trans fits⟩

noncomputable def law (n : Nat) (source : Bits) : PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape (tapeBudget source.length)).map fun tape => cutOutput n (draw source tape)

private theorem law_eq {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    let L := cuts A w
    let p := (cuts_spec A w).1
    law n source = (EncodedSolverBits.fairTape (DefaultFamilySampler.tapeBudget L.length)).map
      (fun tape => (DefaultFamilySampler.draw L p tape).map (fun out => out.1.1)) := by
  let L := cuts A w
  let positive := (cuts_spec A w).1
  let tree := DefaultFamilySampler.choose L positive
  have result (tape : Bits) : cutOutput n (draw source tape) =
      (EncodedSolverBits.run tree tape).map (fun out => out.1.1) := by
    simp [draw,decoded,cutOutput,tree,L,DefaultFamilySampler.draw]
  have joined {count : Nat} (fits : DefaultFamilySampler.tapeBudget L.length ≤ count) :
      (EncodedSolverBits.fairTape count).map (fun tape => (EncodedSolverBits.run tree tape).map
        (fun out => out.1.1)) = (FiniteDrawTrees.ideal tree).map (fun out => some out.1) := by
    have capacity := FiniteDrawTrees.within_mono (DefaultFamilySampler.choose_within L positive) fits
    have fair := EncodedSolverBits.run_fairTape capacity (DefaultFamilySampler.choose_binary L positive)
    have values := congrArg (fun p : PMF (Option (Finset (Edge n) × Bool)) => p.map (Option.map Prod.fst)) fair
    simpa only [PMF.map_comp, Function.comp_def, Option.map_map, Option.map_some, tree] using values
  simp only [law, result, DefaultFamilySampler.draw]
  exact (joined (sampleBits_le decoded)).trans (joined le_rfl).symm

private theorem count_get {T : Type} (family : List T) (P : T → Prop) [DecidablePred P] :
    (∑ i : Fin family.length, if P (family.get i) then (1 : ℕ) else 0) =
      family.countP (fun a => decide (P a)) := by
  induction family with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons,List.countP_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero,List.get_cons_succ',ih,decide_eq_true_eq,Nat.add_comm]
    split <;> simp_all

private theorem uniform_marginal {T : Type} (family : List T) (positive : 0 < family.length)
    (P : T → Prop) [DecidablePred P] :
    probability (FiniteDrawTrees.uniformDraw family.length positive) (fun i => P (family.get i)) =
      (family.countP (fun a => decide (P a)) : ℝ) / (family.length : ℝ) := by
  have each (i : Fin family.length) :
      (if P (family.get i) then ((family.length : ℝ)⁻¹) else 0) =
        ((if P (family.get i) then 1 else 0 : ℕ) : ℝ)*(family.length : ℝ)⁻¹ := by
    split <;> simp_all
  unfold FiniteDrawTrees.uniformDraw
  rw [probability_eq_sum]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  simp_rw [each]
  rw [← Finset.sum_mul,← Nat.cast_sum,count_get,div_eq_mul_inv]

theorem law_spec {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    let p := law n source
    p none = 0 ∧ (∀ cut, some cut ∈ p.support → Good A w cut) ∧
      ∀ e, probability p (fun out => out.elim False (fun X => e ∈ X)) ≤
        16*(originalWeight A w e : ℝ)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let L := cuts A w
  have spec := cuts_spec A w
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · by_contra nonzero
    have supported := (PMF.mem_support_iff _ _).mpr nonzero
    rw [law_eq decoded, DefaultFamilySampler.fairTape_value_law, PMF.mem_support_map_iff] at supported
    obtain ⟨i,_,impossible⟩ := supported
    exact Option.some_ne_none (L.get i) impossible
  · intro X supported
    rw [law_eq decoded, DefaultFamilySampler.fairTape_value_law, PMF.mem_support_map_iff] at supported
    obtain ⟨i,_,same⟩ := supported
    exact spec.2.1 X (Option.some.inj same ▸ List.get_mem L i)
  · intro e
    rw [law_eq decoded]
    have event := DefaultFamilySampler.fairTape_event L spec.1 (fun X => e ∈ X)
    rw [uniform_marginal L spec.1 (fun X : Finset (Edge n) => e ∈ X)] at event
    exact event.trans ((mul_le_mul_of_nonneg_left (spec.2.2 e) (by norm_num)).trans_eq (by ring))

def drawBits (source tape : Bits) : Option (Σ _ : ℕ, Option BitFrame) :=
  (draw source tape).map fun ⟨n,picked⟩ =>
    ⟨n,picked.bind fun ((cut,defaulted), next) =>
      (MeasuredCorridorMaskOutput.write (StoredCorridorMaskBitDraw.encodeCut cut)).map
        fun (bits, fee) => ⟨bits,defaulted,fee,next⟩⟩

theorem decode_drawBits (n : ℕ) (source tape : Bits) :
    AddressedResidualDefaultReadback.decode n (drawBits source tape) = cutOutput n (draw source tape) := by
  cases sampled : draw source tape with
  | none => simp only [drawBits, sampled, Option.map_none, AddressedResidualDefaultReadback.decode, cutOutput]
  | some tagged =>
    obtain ⟨m,picked⟩ := tagged
    by_cases same : m = n
    · subst m
      cases picked with
      | none => simp [drawBits, sampled, AddressedResidualDefaultReadback.decode, cutOutput]
      | some reached =>
        obtain ⟨⟨cut,defaulted⟩,remaining⟩ := reached
        let mask := StoredCorridorMaskBitDraw.encodeCut cut
        obtain ⟨fee,_,wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
        have written : MeasuredCorridorMaskOutput.write (StoredCorridorMaskBitDraw.encodeCut cut) =
            some (mask.toList,fee) := wrote
        have readback := MeasuredCorridorMaskOutput.read_write mask _ _ wrote
        simp [drawBits, sampled, AddressedResidualDefaultReadback.decode, cutOutput, written, readback, mask,
          StoredCorridorMaskBitDraw.encodeCut_value]
    · simp [drawBits, sampled, AddressedResidualDefaultReadback.decode, cutOutput, same]

theorem drawBits_enough {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (enough : tapeBudget source.length ≤ tape.length) :
    ∃ output cut mask used, drawBits source tape = some ⟨n,some output⟩ ∧
      MeasuredCorridorMaskOutput.read n output.bits = some mask ∧ toCut mask = cut ∧ Good A w cut ∧
      output.remaining = (tape.drop used,used) ∧ used ≤ tapeBudget source.length ∧
      output.writerWork ≤ MeasuredCorridorMaskOutput.budget n := by
  obtain ⟨cut,defaulted,used,found,valid,count⟩ := draw_enough decoded tape enough
  let mask := StoredCorridorMaskBitDraw.encodeCut cut
  obtain ⟨fee,bound,wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
  refine ⟨⟨mask.toList,defaulted,fee,(tape.drop used,used)⟩,cut,mask,used,?_,
    MeasuredCorridorMaskOutput.read_write mask _ _ wrote,StoredCorridorMaskBitDraw.encodeCut_value cut,valid,
    rfl,count,bound⟩
  have encoded : StoredCorridorMaskBitDraw.encodeCut cut = mask := rfl
  simp only [drawBits, found, Option.map_some, Option.bind_some, encoded, wrote]

noncomputable def literalLaw (n : Nat) (source : Bits) : PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape (tapeBudget source.length)).map fun tape =>
    AddressedResidualDefaultReadback.decode n (drawBits source tape)

theorem literalLaw_spec {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    let p := literalLaw n source
    p none = 0 ∧ (∀ cut, some cut ∈ p.support → Good A w cut) ∧
      ∀ e, probability p (fun out => out.elim False (fun X => e ∈ X)) ≤
        16*(originalWeight A w e : ℝ)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  simpa only [literalLaw, decode_drawBits, law] using law_spec decoded

end DirectedFlowCutGap.GuardedAlignedDefaultDraw
