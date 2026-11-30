import DirectedFlowCutGap.BinaryMaskProjections

/-! Compose the measured retained-index and label scans for the weighted
vertex pullback. The earlier returned mask and reported fee stay exact. -/
namespace DirectedFlowCutGap.MeasuredVertexPullbacks

open EncodedUnitCostPreparation (Prepared)
open EncodedUnitCostReplication
open CachedScalarRead (sumMeasured sum_value sum_paid)

private def coreWidth {R : Type*} [Semiring R] (n m : R) : R :=
  n*(20*m+20)+34*m+3*n+22

def coreBudget {R : Type*} [Semiring R] (n m : R) : R :=
  BinaryMaskProjections.budget n m 20 (coreWidth n m)

def coreFromLabels {A : Type} {n m : ℕ} (labels : Vector A m) (key : A → Fin (3*n))
    (mask : Vector Bool m) : (Vector Bool n × ℕ) × ℕ :=
  BinaryMaskProjections.coreFromLabels labels key mask 0

def core {n : ℕ} (prepared : Prepared n) (mask : Vector Bool prepared.size) : (Vector Bool n × ℕ) × ℕ :=
  coreFromLabels prepared.ports id mask

theorem coreFromLabels_value {A : Type} {n : ℕ} (prepared : Prepared n) (labels : Vector A prepared.size)
    (key : A → Fin (3*n)) (same : ∀ i : Fin prepared.size, key labels[i.val]=prepared.ports[i.val])
    (mask : Vector Bool prepared.size) :
    (coreFromLabels labels key mask).1=prepared.pullbackMaskWithCost mask :=
  BinaryMaskProjections.coreFromLabels_value prepared labels key same mask 0

theorem core_value {n : ℕ} (prepared : Prepared n) (mask : Vector Bool prepared.size) :
    (core prepared mask).1=prepared.pullbackMaskWithCost mask :=
  BinaryMaskProjections.core_value prepared mask 0

private theorem width_of_le {x B : ℕ} (bound : x ≤ B) : x.size ≤ B :=
  (Nat.size_le.mpr Nat.lt_two_pow_self).trans bound

theorem coreFromLabels_paid {A : Type} {n m : ℕ} (labels : Vector A m) (key : A → Fin (3*n))
    (mask : Vector Bool m) : (coreFromLabels labels key mask).2 ≤ coreBudget n m := by
  let B := coreWidth n m
  have size (x : ℕ) (bound : x ≤ B) : x.size ≤ B := width_of_le bound
  have width : m.size ≤ B := size m (by unfold B coreWidth; omega)
  have address : (0+2*m).size ≤ B := size _ (by unfold B coreWidth; omega)
  have port : (3*n).size ≤ B := size _ (by unfold B coreWidth; omega)
  have scan : (m*20+1).size ≤ B := size _ (by unfold B coreWidth; omega)
  have step : (20 : ℕ).size ≤ B := size _ (by unfold B coreWidth; omega)
  have total : (n*(20*m+20)+14*m+20).size ≤ B := size _ (by unfold B coreWidth; omega)
  exact BinaryMaskProjections.coreFromLabels_paid labels key mask 0 width address port scan step total

theorem core_paid {n : ℕ} (prepared : Prepared n) (mask : Vector Bool prepared.size) :
    (core prepared mask).2 ≤ coreBudget n prepared.size :=
  coreFromLabels_paid prepared.ports id mask

private def fiberWidth {R : Type*} [Semiring R] (m N : R) : R :=
  m*(9*N+20)+23*N+m+22

def fiberBudget {R : Type*} [Semiring R] (m N : R) : R :=
  BinaryMaskProjections.budget m N 9 (fiberWidth m N)

def fiber {m N : ℕ} {counts : Vector ℕ m} (labels : Vector (Clone counts) N) (mask : Vector Bool N) :
    (Vector Bool m × ℕ) × ℕ :=
  BinaryMaskProjections.fiber labels mask 0

theorem fiber_value {m N : ℕ} {counts : Vector ℕ m} (labels : Vector (Clone counts) N) (mask : Vector Bool N) :
    (fiber labels mask).1=fullFiberMaskWithCost counts labels mask :=
  BinaryMaskProjections.fiber_value counts labels mask 0

theorem fiber_paid {m N : ℕ} {counts : Vector ℕ m} (labels : Vector (Clone counts) N) (mask : Vector Bool N) :
    (fiber labels mask).2 ≤ fiberBudget m N := by
  let B := fiberWidth m N
  have size (x : ℕ) (bound : x ≤ B) : x.size ≤ B := width_of_le bound
  have width : N.size ≤ B := size N (by unfold B fiberWidth; omega)
  have address : (0+2*N).size ≤ B := size _ (by unfold B fiberWidth; omega)
  have label : m.size ≤ B := size m (by unfold B fiberWidth; omega)
  have scan : (N*9+1).size ≤ B := size _ (by unfold B fiberWidth; omega)
  have step : (9 : ℕ).size ≤ B := size _ (by unfold B fiberWidth; omega)
  have total : (m*(9*N+20)+14*N+20).size ≤ B := size _ (by unfold B fiberWidth; omega)
  exact BinaryMaskProjections.fiber_paid labels mask 0 width address label scan step total

def sample {n : ℕ} (prepared : Prepared n) (counts : Vector ℕ prepared.size) (replica : Replica counts)
    (mask : Vector Bool (cloneList counts).length) : (Vector Bool n × ℕ) × ℕ :=
  let full := fiber replica.labels mask
  let original := core prepared full.1.1
  let fees := sumMeasured [full.1.2,original.1.2,4]
  ((original.1.1,fees.1),full.2+original.2+fees.2+4)

theorem sample_value {n : ℕ} (prepared : Prepared n) (counts : Vector ℕ prepared.size) (replica : Replica counts)
    (mask : Vector Bool (cloneList counts).length) :
    (sample prepared counts replica mask).1=prepared.pullbackSampleWithCost counts replica mask := by
  simp only [sample,fiber_value,core_value,sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,
    Prepared.pullbackSampleWithCost,Nat.add_assoc]

private def sampleWidth {R : Type*} [Semiring R] (n m N : R) : R :=
  9*m*N+20*m+14*N+10+(20*n*m+20*n+14*m+10)+4

def sampleBudget {R : Type*} [Semiring R] (n m N : R) : R :=
  fiberBudget m N+coreBudget n m+3*(96*(sampleWidth n m N+2)^2+4)+5

theorem coreBudget_mono {n n' m m' : ℕ} (rows : n ≤ n') (entries : m ≤ m') :
    coreBudget n m ≤ coreBudget n' m' := by
  unfold coreBudget coreWidth
  gcongr

theorem coreBudget_eval (n m : Polynomial ℕ) (x : ℕ) :
    (coreBudget n m).eval x=coreBudget (n.eval x) (m.eval x) := by
  simp only [coreBudget,coreWidth,BinaryMaskProjections.budget_eval,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_ofNat]

private theorem sampleBudget_mono {n n' m m' N N' : ℕ} (rows : n ≤ n') (ports : m ≤ m')
    (entries : N ≤ N') : sampleBudget n m N ≤ sampleBudget n' m' N' := by
  unfold sampleBudget coreBudget coreWidth fiberBudget fiberWidth sampleWidth
  gcongr

def budget {R : Type*} [Semiring R] (n : R) : R := sampleBudget n (3*n) (4*n^2)

theorem budget_mono {n n' : ℕ} (grow : n ≤ n') : budget n ≤ budget n' := by
  exact sampleBudget_mono grow (by gcongr) (by gcongr)

theorem coreBudget_le {n m : ℕ} (ports : m ≤ 3*n) : coreBudget n m ≤ budget n := by
  have bound := coreBudget_mono (n:=n) le_rfl ports
  unfold budget sampleBudget
  omega

theorem sampleBudget_le {n m N : ℕ} (ports : m ≤ 3*n) (entries : N ≤ 4*n^2) :
    sampleBudget n m N ≤ budget n :=
  sampleBudget_mono le_rfl ports entries

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,sampleBudget,coreBudget,coreWidth,fiberBudget,fiberWidth,sampleWidth,
    BinaryMaskProjections.budget_eval,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat]

theorem sample_paid {n : ℕ} (prepared : Prepared n) (counts : Vector ℕ prepared.size) (replica : Replica counts)
    (mask : Vector Bool (cloneList counts).length) :
    (sample prepared counts replica mask).2 ≤ sampleBudget n prepared.size (cloneList counts).length := by
  let full := fiber replica.labels mask
  let original := core prepared full.1.1
  let fields := [full.1.2,original.1.2,4]
  let W := sampleWidth n prepared.size (cloneList counts).length
  have paidFiber := fiber_paid replica.labels mask
  have paidCore := core_paid prepared full.1.1
  have total : fields.sum=W := by
    simp only [fields,full,original,W,List.sum_cons,List.sum_nil,Nat.add_zero,fiber_value,core_value,
      fullFiberMaskWithCost_work,Prepared.pullbackMaskWithCost_work,sampleWidth]
    ring
  have fits : fields.sum.size ≤ W := total ▸ width_of_le le_rfl
  have fee := sum_paid fields fits
  change full.2+original.2+(sumMeasured fields).2+4 ≤ _
  change full.2 ≤ _ at paidFiber
  change original.2 ≤ _ at paidCore
  change (sumMeasured fields).2 ≤ 3*(96*(W+2)^2+4)+1 at fee
  unfold sampleBudget
  change _ ≤ fiberBudget _ _+coreBudget _ _+3*(96*(W+2)^2+4)+5
  omega

end DirectedFlowCutGap.MeasuredVertexPullbacks
