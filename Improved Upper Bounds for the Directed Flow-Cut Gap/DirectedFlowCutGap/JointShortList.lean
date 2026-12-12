import DirectedFlowCutGap.MinimumListLoss

/-! A single list inherits both the adjusted-budget guarantee
and the bound obtained by comparing with every short family.
No computation of either universal gap is needed. -/
namespace DirectedFlowCutGap.JointShortList

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open ShortFamilyOriginalFactor (factor)
open ShortListPlay (rounds)
open ShortListPrices (freq Witness)
open ShortFamilyBenchmark (target)
open TotalDiscountWeights (select)
open MinimumListLoss (better better_spec)

variable {n : ℕ}

def run (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  let left := TotalDiscountList.build A w
  let right := (ShortFamilySearch.run A w (2*n)).value
  better (originalWeight A w) left right

def Valid (A : Adjacency n) (w : Weights n) (L : List (Finset (Edge n))) : Prop :=
  0 < L.length ∧ L.length ≤ rounds (2*n) ∧ ∀ X ∈ L, Good A w X

def Law (A : Adjacency n) (w : Weights n) (b : ℝ) : Prop :=
  ∀ e, freq (run A w) e ≤ b * (originalWeight A w e : ℝ)

theorem Law.mono {A : Adjacency n} {w : Weights n} {a b : ℝ} (h : Law A w a) (le : a ≤ b) :
    Law A w b := fun e => (h e).trans (mul_le_mul_of_nonneg_right le (NNRat.cast_nonneg _))

theorem both (pos : 0 < n) (A : Adjacency n) (w : Weights n) :
    let k := (ShortFamilySearch.run A w (2*n)).level
    Valid A w (run A w) ∧ Law A w (8*(factor A (select A w) : ℝ)) ∧ Law A w (4*(k : ℝ)) := by
  let L := TotalDiscountList.build A w
  let z := ShortFamilySearch.run A w (2*n)
  let a := 8*(factor A (select A w) : ℝ)
  let b := 4*(z.level : ℝ)
  obtain ⟨lp,ll,lg,left⟩ := TotalDiscountList.build_spec pos A w
  obtain ⟨_,⟨rp,rl,rg,right⟩,_⟩ :=
    ShortFamilySearch.guaranteed A w (T:=2*n) (by omega) (by omega)
  have right' (e : Edge n) : freq z.value e ≤ b*(originalWeight A w e : ℝ) := by
    simpa only [target,NNRat.cast_mul,NNRat.cast_natCast,← mul_assoc] using right e
  have law : Law A w (min a b) :=
    better_spec (w:=originalWeight A w) (a:=a) (b:=b) (by unfold a; positivity)
      (by unfold b; positivity) left right'
  refine ⟨?_,law.mono (min_le_left ..),law.mono (min_le_right ..)⟩
  simp only [run,better]
  split
  · exact ⟨lp,ll,lg⟩
  · exact ⟨rp,rl,rg⟩

theorem competitive (pos : 0 < n) {A : Adjacency n} {w : Weights n} {a : ℕ}
    {R : List (Finset (Edge n))} (h : Witness (Good A w) (target A w a) (2*n) R) :
    Law A w (4*(a : ℝ)) := by
  have le := (ShortFamilySearch.compare (by omega : n ≤ 2*n) h).1
  exact (both pos A w).2.2.mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num))

theorem at_budget (pos : 0 < n) (A : Adjacency n) (w : Weights n) {B : ℝ≥0}
    (enough : totalEdgeWeight (graph A) (weights (select A w)) ≤ B) :
    Law A w (8*(ExactFlowCutGap.efg n B : ℝ)) := by
  apply (both pos A w).2.1.mono
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (ExactFlowCutGap.efg_mono_weight pos enough)) (by norm_num)

theorem original_of_search (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (hit : (AutomaticDistanceDiscount.choose A w).isSome = true) :
    Law A w (8*(factor A w : ℝ)) :=
  at_budget pos A w (TotalDiscountWeights.at_most_original pos hit)

theorem original_of_level (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (small : (ShortFamilySearch.run A w (2*n)).level ≤ 2*factor A w) :
    Law A w (8*(factor A w : ℝ)) := by
  apply (both pos A w).2.2.mono
  have le : ((ShortFamilySearch.run A w (2*n)).level : ℝ) ≤ 2*(factor A w : ℝ) := by
    exact_mod_cast small
  linarith

end DirectedFlowCutGap.JointShortList
