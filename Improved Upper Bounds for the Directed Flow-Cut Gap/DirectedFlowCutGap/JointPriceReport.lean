import DirectedFlowCutGap.ObservedPriceLoss

/-! Share the actual short-list search between the candidate comparison
and the numerical certificate. No extra calls to the priced cut routine. -/
namespace DirectedFlowCutGap.JointPriceReport
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open ShortFamilyOriginalFactor (factor)
open JointShortList (Law Valid)
open ComputedPriceLower (collect certified)
open ObservedPriceLoss (overhead penalty)
open JointShortCertificate (check)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower)
variable {n : ℕ}

structure Report (n : ℕ) where
  cuts : List (Finset (Edge n))
  level : ℕ
  lower : ℕ
  multiplier : ℕ
  accepted : Bool

def inspect (A : Adjacency n) (w : Weights n) : Report n :=
  let T := 2*n
  let left := TotalDiscountList.build A w
  let z := ShortFamilySearch.run A w T
  let cuts := MinimumListLoss.better (originalWeight A w) left z.value
  let b := max (certifiedLower A w) (collect A w T z.level)
  ⟨cuts,z.level,b,1+penalty A w T (z.level-1),check A w cuts b⟩

theorem spec (pos : 0 < n) (A : Adjacency n) (w : Weights n) :
    let r := inspect A w
    r.cuts = JointShortList.run A w ∧ Valid A w r.cuts ∧
    r.level ≤ n ∧ r.lower ≤ factor A w ∧
    Law A w (4*(r.multiplier : ℝ)*(factor A w : ℝ)) ∧
    (r.accepted = true → Law A w (8*(factor A w : ℝ))) ∧
    (r.accepted = false → 2 < r.multiplier) := by
  refine ⟨rfl,(JointShortList.both pos A w).1,
    ComputedPriceLower.width A w (T:=2*n) (by omega) (by omega),
    ComputedPriceLower.valid A w (T:=2*n) (by omega) (by omega),
    ObservedPriceLoss.joint pos A w,fun h => JointPriceCertificate.sound pos h,?_⟩
  intro failed
  have h := (JointPriceCertificate.obstruction pos (A:=A) (w:=w) failed).1
  let a := (ShortFamilySearch.run A w (2*n)).level - 1
  have more : 1 < penalty A w (2*n) a := by
    rw [penalty,Nat.lt_ceil]
    simpa only [Nat.cast_one,a] using h
  change 2 < 1 + penalty A w (2*n) a
  omega

end DirectedFlowCutGap.JointPriceReport
