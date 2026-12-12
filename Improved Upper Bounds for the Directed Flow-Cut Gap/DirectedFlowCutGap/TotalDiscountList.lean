import DirectedFlowCutGap.TotalDiscountWeights

/-! A total short constructor at the selected weight budget. The
horizon uses the number of vertices alone, since the adjusted total
is bounded by the number of ordered vertex pairs. -/
namespace DirectedFlowCutGap.TotalDiscountList

open scoped NNReal NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (originalWeight originalWeight_eq originalTotal Good)
open RationalExactEdgeOracle (Edge)
open RationalTunableEdgeFamily (originalTotal_value)
open VertexDiscountPaths (floorAt)
open ExactFlowCutGap (clipped_total_le_card)
open ShortFamilyOriginalFactor (factor)
open ShortListPrices (freq)
open ShortListPlay (rounds)
open TotalDiscountWeights (select properties at_most_clipped)

variable {n : ℕ}

def capacity (n : ℕ) : ℚ≥0 := ((2*n : ℕ) : ℚ≥0)*((2*n : ℕ) : ℚ≥0)

theorem mass (A : Adjacency n) (w : Weights n) :
    originalTotal A (select A w) ≤ 2*capacity n := by
  have card : (graphEdges (graph A)).card ≤ n*n := by
    simpa using Finset.card_le_univ (graphEdges (graph A))
  have bound : originalTotal A (select A w) ≤ (n : ℚ≥0)*n := by
    rw [← NNRat.cast_le (K:=ℝ≥0),originalTotal_value,NNRat.cast_mul,NNRat.cast_natCast]
    exact ((at_most_clipped A w).trans (clipped_total_le_card _ _)).trans (by exact_mod_cast card)
  apply bound.trans
  have hn : (n : ℚ≥0) ≤ ((2*n : ℕ) : ℚ≥0) := Nat.cast_le.mpr (by omega)
  exact (mul_le_mul' hn hn).trans (le_mul_of_one_le_left zero_le (by norm_num))

theorem actual (pos : 0 < n) (A : Adjacency n) (w : Weights n) (e : Edge n) :
    let q := select A w
    originalWeight A q e ≤ 2*originalWeight A w e ∧
    (0 < originalWeight A q e → ((2*n : ℕ) : ℚ≥0)⁻¹ ≤ originalWeight A q e) := by
  have lower : (((((2*n : ℕ) : ℚ≥0)⁻¹) : ℚ≥0) : ℝ≥0) = floorAt n := by simp [floorAt]
  dsimp only
  rw [← NNRat.cast_le (K:=ℝ≥0),← NNRat.cast_pos (K:=ℝ≥0),← NNRat.cast_le (K:=ℝ≥0),lower,
    NNRat.cast_mul,NNRat.cast_ofNat,originalWeight_eq,originalWeight_eq]
  by_cases edge : (graph A).Adj e.1 e.2
  · rw [actualEdgeWeight_of_adj _ _ edge,actualEdgeWeight_of_adj _ _ edge]
    exact (properties pos A w).2 e
  · simp [actualEdgeWeight_of_not_adj _ _ edge]

def build (A : Adjacency n) (w : Weights n) :=
  FactorFreeFloorFamily.family A (select A w) (2*n) (capacity n)

theorem build_spec (pos : 0 < n) (A : Adjacency n) (w : Weights n) :
    let L := build A w
    0 < L.length ∧ L.length ≤ rounds (2*n) ∧ (∀ X ∈ L, Good A w X) ∧
    ∀ e, freq L e ≤ 8*(factor A (select A w) : ℝ)*(originalWeight A w e : ℝ) := by
  let q := select A w
  let a := factor A q
  have valid : HasEdgeRoundingFactor (graph A) (weights q) (a : ℝ) :=
    ExactFlowCutGap.efg_bound n _ (graph A) (weights q) rfl
  have len := FactorFreeFloorFamily.length A q (2*n) (capacity n)
  obtain ⟨good,law⟩ := FactorFreeFloorFamily.family_spec A q (N:=2*n) (capacity n)
    (by omega) (by omega) (mass A w) (fun e => (actual pos A w e).2) valid
  refine ⟨len.1,len.2,?_,fun e => (law e).trans ?_⟩
  · intro X listed
    obtain ⟨⟨edges,cut⟩,_⟩ := good X listed
    exact ⟨edges,fun s t demand => cut s t
      ((demands_iff A q (s,t)).mpr ((properties pos A w).1 ((demands_iff A w (s,t)).mp demand)))⟩
  · have weight : (originalWeight A q e : ℝ) ≤ 2*(originalWeight A w e : ℝ) := by
      exact_mod_cast (actual pos A w e).1
    calc
      _ ≤ 4*(2*(originalWeight A w e : ℝ))*(a : ℝ) := by gcongr
      _ = 8*(a : ℝ)*(originalWeight A w e : ℝ) := by ring

end DirectedFlowCutGap.TotalDiscountList
