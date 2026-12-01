import DirectedFlowCutGap.DefaultFamilySampler
import DirectedFlowCutGap.RationalOriginalEdgeSampler

/-! A bounded fair tape always supplies a valid original edge cut when the
frame decodes and has enough bits. On trial exhaustion the first admissible
cut is chosen with a multiplicative marginal bound at the original factor. -/
namespace DirectedFlowCutGap.RationalOriginalEdgeDefaultDraw

open scoped BigOperators ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalOriginalEdgeSampler (cuts cuts_spec)
open DefaultFamilySampler (tapeBudget)
open FiniteAmplification (probability probability_eq_sum)

abbrev Result (n : ℕ) := (Finset (Edge n) × Bool) × EncodedSolverBits.Tape

def draw (source tape : Bits) : Option (Σ n, Option (Result n)) :=
  (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
    ⟨n,DefaultFamilySampler.draw (cuts A w) (cuts_spec A w).1 tape⟩

theorem draw_enough {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (tape : Bits)
    (enough : tapeBudget (cuts A w).length ≤ tape.length) :
    ∃ X defaulted used, draw source tape = some ⟨n,some ((X,defaulted),(tape.drop used,used))⟩ ∧
      Good A w X ∧ used ≤ tapeBudget (cuts A w).length := by
  let family := cuts A w
  have spec := cuts_spec A w
  obtain ⟨X,defaulted,used,result,bounded⟩ := DefaultFamilySampler.draw_enough family spec.1 tape enough
  have inside := DefaultFamilySampler.draw_member family spec.1 result
  exact ⟨X,defaulted,used,by simp only [draw,decoded,Option.map_some,result,family],spec.2.1 X inside,bounded⟩

def cutOutput (n : ℕ) : Option (Σ m, Option (Result m)) → Option (Finset (Edge n))
  | none => none
  | some ⟨m,picked⟩ => if h : m=n then picked.map (fun out => h ▸ out.1.1) else none

private theorem count_get {A : Type} (family : List A) (P : A → Prop) [DecidablePred P] :
    (∑ i : Fin family.length, if P (family.get i) then (1 : ℕ) else 0) = family.countP (fun a => decide (P a)) := by
  induction family with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons,List.countP_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero,List.get_cons_succ',ih,decide_eq_true_eq,Nat.add_comm]
    split <;> simp_all

private theorem uniform_marginal {A : Type} (family : List A) (positive : 0 < family.length)
    (P : A → Prop) [DecidablePred P] :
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

theorem draw_law {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) :
    let family := cuts A w
    let law := (EncodedSolverBits.fairTape (tapeBudget family.length)).map (fun tape => cutOutput n (draw source tape))
    ∀ e, probability law (fun out => out.elim False (fun X => e ∈ X)) ≤
      16*(originalWeight A w e : ℝ)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let family := cuts A w
  have spec := cuts_spec A w
  dsimp only
  intro e
  have same (tape : Bits) : cutOutput n (draw source tape) =
      (DefaultFamilySampler.draw family spec.1 tape).map (fun out => out.1.1) := by
    simp [draw,decoded,cutOutput,family]
  simp only [same]
  have event := DefaultFamilySampler.fairTape_event family spec.1 (fun X => e ∈ X)
  rw [uniform_marginal family spec.1 (fun X : Finset (Edge n) => e ∈ X)] at event
  refine event.trans ?_
  calc
    _ ≤ 2*(8*(originalWeight A w e : ℝ)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)) :=
      mul_le_mul_of_nonneg_left (spec.2.2 e) (by norm_num)
    _ = _ := by ring

end DirectedFlowCutGap.RationalOriginalEdgeDefaultDraw
