import DirectedFlowCutGap.RationalTunableEdgeWire

/-! Choose a safe precision from the original total and draw from the
verified tunable edge family. The catalogue is acquired only when needed. -/
namespace DirectedFlowCutGap.RationalAdaptiveEdgeWire

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalTotal originalWeight Good)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open RationalTunableEdgeFamily (family guardedFamily originalTotal_value)
open UniversalEdgeBudgetProfile (build choosePrecision)
open ExactFlowCutGap (efg)

abbrev Catalogue := RationalTunableEdgeWire.Catalogue

def historyUsing {n : Nat} (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n - 1))
    (A : Adjacency n) (w : Weights n) : Option (RationalWeakFamily.History (Edge n)) :=
  let W := originalTotal A w
  if W < 1 then some (family 1 A w 0)
  else
    let profile := table ()
    guardedFamily profile (choosePrecision profile W) A w

theorem historyUsing_value {n : Nat} (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n - 1))
    (A : Adjacency n) (w : Weights n) :
    historyUsing table A w = guardedFamily (table ()) (choosePrecision (table ()) (originalTotal A w)) A w := by
  by_cases small : originalTotal A w < 1
  · simp [historyUsing, choosePrecision, RationalTunableEdgeFamily.guardedFamily,
      RationalTunableEdgeFamily.guardedFamilyUsing, small]
  · simp only [historyUsing, ite_eq_right small]

def prepare (catalogue : Catalogue) (source : Bits) : Option (Σ n, RationalWeakFamily.History (Edge n)) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n, A, w⟩ =>
    if 0 < n then (historyUsing (fun _ => catalogue n) A w).map (fun H => ⟨n, H⟩) else none

def draw (catalogue : Catalogue) (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) :=
  (prepare catalogue source).map fun ⟨n, H⟩ =>
    ⟨n, EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape⟩

theorem draw_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none)
    (catalogue : Catalogue) (trials : Nat) (tape : Bits) : draw catalogue source trials tape = none := by
  simp only [draw, prepare, invalid, Option.bind_none, Option.map_none]

theorem prepare_value {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (catalogue : Catalogue) (vertices : 0 < n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) :
    prepare catalogue source =
      RationalTunableEdgeWire.prepare catalogue (choosePrecision (catalogue n) (originalTotal A w)) source := by
  simp only [prepare, RationalTunableEdgeWire.prepare, decoded, Option.bind_some, ite_eq_left vertices,
    historyUsing_value, RationalTunableEdgeFamily.guardedFamilyUsing_value]

theorem draw_value {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (catalogue : Catalogue) (vertices : 0 < n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) (trials : Nat) (tape : Bits) :
    draw catalogue source trials tape =
      RationalTunableEdgeWire.draw catalogue (choosePrecision (catalogue n) (originalTotal A w)) source trials tape := by
  simp only [draw, prepare_value catalogue vertices decoded, RationalTunableEdgeWire.draw]

private theorem choosePrecision_positive {n : Nat} (table : Vector (Option RationalStrictBudget.Threshold) (n - 1))
    (W : ℚ≥0) : 0 < choosePrecision table W := by
  unfold choosePrecision
  split
  · exact Nat.one_pos
  · dsimp only
    split
    · exact Nat.one_pos
    · omega

theorem prepare_accepted {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 0 < n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) :
    (prepare build source).isSome = true := by
  rw [prepare_value build vertices decoded]
  apply (RationalTunableEdgeWire.prepare_guard vertices decoded).mpr
  by_cases two : 2 ≤ n
  · have accepted := UniversalEdgeBudgetProfile.choosePrecision_accepted two (originalTotal A w)
    simpa only [originalTotal_value] using accepted
  · have few : n ≤ 1 := by omega
    refine ⟨choosePrecision_positive _ _, Or.inr ?_⟩
    rw [ExactFlowCutGap.efg_zero_of_card_le_one few _, ExactFlowCutGap.efg_zero_of_card_le_one few _]

theorem draw_used {source : Bits} {catalogue : Catalogue} {n : Nat} {H : RationalWeakFamily.History (Edge n)}
    (prepared : prepare catalogue source = some ⟨n, H⟩) (trials : Nat) (tape : Bits)
    (enough : trials * FairBitWords.width H.cuts.length ≤ tape.length) :
    ∃ cut paid used, draw catalogue source trials tape = some ⟨n, some ((cut, paid), (tape.drop used, used))⟩ ∧
      used ≤ trials * FairBitWords.width H.cuts.length := by
  obtain ⟨cut, paid, used, result, bounded⟩ := BinaryFamilySampler.choose_used H.cuts trials tape enough
  exact ⟨cut, paid, used, by simp only [draw, prepared, Option.map_some, result], bounded⟩

theorem draw_spec {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 0 < n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) :
    let W := totalEdgeWeight (graph A) (weights w)
    let k := choosePrecision (build n) (originalTotal A w)
    ∃ H : RationalWeakFamily.History (Edge n), prepare build source = some ⟨n, H⟩ ∧
      0 < H.cuts.length ∧ H.cuts.length ≤ RationalWeakFamily.edgeRounds (n * k) (originalTotal A w) ∧
      (∀ X ∈ H.cuts, Good A w X) ∧
      ∀ trials,
        let q := trials * FairBitWords.width H.cuts.length
        let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw build source trials tape))
        p none = BoundedBitRejection.law H.cuts.length trials none ∧
        ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
          16 * (originalWeight A w e : ℝ) * (efg n W : ℝ) := by
  dsimp only
  let k := choosePrecision (build n) (originalTotal A w)
  cases selected : guardedFamily (build n) k A w with
  | none =>
    have accepted := prepare_accepted vertices decoded
    simp only [prepare, decoded, Option.bind_some, ite_eq_left vertices, historyUsing_value] at accepted
    change ((guardedFamily (build n) k A w).map _).isSome = true at accepted
    simp [selected] at accepted
  | some H =>
    have prepared : prepare build source = some ⟨n, H⟩ := by
      simp only [prepare, decoded, Option.bind_some, ite_eq_left vertices, historyUsing_value]
      change (guardedFamily (build n) k A w).map _ = _
      simp only [selected, Option.map_some]
    have details := (RationalTunableEdgeFamily.guardedFamily_spec (k := k) vertices A w).2 H (by simp [selected])
    refine ⟨H, prepared, details.1, details.2.1, details.2.2.1, fun trials => ?_⟩
    simp only [draw_value build vertices decoded]
    exact RationalTunableEdgeWire.draw_law vertices decoded selected trials

end DirectedFlowCutGap.RationalAdaptiveEdgeWire
