import DirectedFlowCutGap.DiscountPreparation

/-! Produce a short list with the coefficient eight at the original
budget whenever the automatic discount search succeeds. -/
namespace DirectedFlowCutGap.AutomaticDiscountFamily

open scoped NNReal NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (originalWeight originalWeight_eq originalTotal Good)
open RationalExactEdgeOracle (Edge)
open RationalWeakFamily (edgeRounds)
open RationalTunableEdgeFamily (originalTotal_value)
open ExactFlowCutGap (efg efg_round_atMost)
open DiscountPreparation (prepare prepare_eq Ready ready)
open VertexDiscountPaths (floorAt)

variable {n : ℕ}

theorem actual {A : Adjacency n} {w q : Weights n} (ok : Ready A w q) (e : Edge n) :
    originalWeight A q e ≤ 2*originalWeight A w e ∧
    (0 < originalWeight A q e → ((2*n : ℕ) : ℚ≥0)⁻¹ ≤ originalWeight A q e) := by
  have lower : (((((2*n : ℕ) : ℚ≥0)⁻¹) : ℚ≥0) : ℝ≥0) = floorAt n := by simp [floorAt]
  rw [← NNRat.cast_le (K:=ℝ≥0),← NNRat.cast_pos (K:=ℝ≥0),← NNRat.cast_le (K:=ℝ≥0),lower,
    NNRat.cast_mul,NNRat.cast_ofNat,originalWeight_eq,originalWeight_eq]
  by_cases edge : (graph A).Adj e.1 e.2
  · rw [actualEdgeWeight_of_adj _ _ edge,actualEdgeWeight_of_adj _ _ edge]
    exact ok.bound e
  · simp [actualEdgeWeight_of_not_adj _ _ edge]

def build (A : Adjacency n) (w q : Weights n) :=
  FactorFreeFloorFamily.family A q (2*n) (originalTotal A w)

def run (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  (prepare A w).map (build A w)

theorem success (A : Adjacency n) (w : Weights n) :
    (run A w).isSome = true ↔ (AutomaticDistanceDiscount.choose A w).isSome = true := by
  simp [run,prepare_eq]

def Guarantee (A : Adjacency n) (w : Weights n) (L : List (Finset (Edge n))) : Prop :=
  0 < L.length ∧ L.length ≤ edgeRounds (2*n) (originalTotal A w) ∧
  (∀ X ∈ L, Good A w X) ∧
  ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
    8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)

theorem build_spec (pos : 0 < n) {A : Adjacency n} {w q : Weights n} (ok : Ready A w q) :
    Guarantee A w (build A w q) := by
  let a := efg n (totalEdgeWeight (graph A) (weights w))
  have valid : HasEdgeRoundingFactor (graph A) (weights q) (a : ℝ) := by
    apply efg_round_atMost pos
    rw [← originalTotal_value,← originalTotal_value]
    exact NNRat.cast_le.mpr ok.total
  have room : originalTotal A q ≤ 2*originalTotal A w := by
    rw [two_mul]
    exact ok.total.trans (le_add_of_nonneg_right zero_le)
  have length := FactorFreeFloorFamily.length A q (2*n) (originalTotal A w)
  obtain ⟨good,freq⟩ := FactorFreeFloorFamily.family_spec A q (N:=2*n) (originalTotal A w)
    (by omega) (by omega) room (fun e => (actual ok e).2) valid
  refine ⟨length.1,length.2,?_,fun e => (freq e).trans ?_⟩
  · intro X listed
    obtain ⟨⟨edges,cut⟩,_⟩ := good X listed
    exact ⟨edges,fun s t demand => cut s t
      ((demands_iff A q (s,t)).mpr (ok.keep ((demands_iff A w (s,t)).mp demand)))⟩
  · have weight : (originalWeight A q e : ℝ) ≤ 2*(originalWeight A w e : ℝ) := by
      exact_mod_cast (actual ok e).1
    calc
      _ ≤ 4*(2*(originalWeight A w e : ℝ))*(a : ℝ) := by gcongr
      _ = _ := by unfold a; ring

theorem run_spec (pos : 0 < n) {A : Adjacency n} {w : Weights n} {L : List (Finset (Edge n))}
    (hit : run A w = some L) : Guarantee A w L := by
  obtain ⟨q,selected,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact build_spec pos (ready pos selected)

end DirectedFlowCutGap.AutomaticDiscountFamily
