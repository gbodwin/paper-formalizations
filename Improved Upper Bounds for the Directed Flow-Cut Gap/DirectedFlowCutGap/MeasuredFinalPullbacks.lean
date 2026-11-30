import DirectedFlowCutGap.MeasuredVertexPullbacks
import DirectedFlowCutGap.EncodedUniformOutput
import DirectedFlowCutGap.EncodedHeavyVertexOutput

/-! Read the native chain and residual labels directly during the final
projection. Preserve the exact former mask and its recorded fee. -/
namespace DirectedFlowCutGap.MeasuredFinalPullbacks

open Polynomial EncodedUniformChain
open EncodedUniformOutput (originalView originalMaskWithCost)
open EncodedHeavyVertexPreparation (Residual liftView combinedMaskWithCost)
open EncodedUnitCostPreparation (Prepared)
open EncodedPortPreparation (encodePort)
open MeasuredVertexPullbacks (coreFromLabels coreFromLabels_value coreFromLabels_paid coreBudget)
open BinaryNaturalOperations (mul mul_value mul_paid size_le_self)
open CachedScalarRead (sumMeasured sum_value sum_paid)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childCeiling childBudget_le)

private theorem width_of_le {x W : ℕ} (bound : x ≤ W) : x.size ≤ W :=
  (size_le_self x).trans bound

def chain {n : ℕ} {k : Vector ℕ (3*n)} (out : Chain k) (mask : Vector Bool out.size) :
    (Vector Bool n × ℕ) × ℕ :=
  let pulled := coreFromLabels out.labels Sigma.fst mask
  let labels := mul 20 out.size
  let work := sumMeasured [labels.1,10,pulled.1.2,4]
  ((pulled.1.1,work.1),pulled.2+labels.2+work.2+4)

private theorem chainCore_value {n : ℕ} {k : Vector ℕ (3*n)} (out : Chain k) (mask : Vector Bool out.size) :
    (coreFromLabels out.labels Sigma.fst mask).1=(originalView out).pullbackMaskWithCost mask :=
  coreFromLabels_value (originalView out) out.labels Sigma.fst (fun i => by
    simp only [originalView,Vector.getElem_map]) mask

theorem chain_value {n : ℕ} {k : Vector ℕ (3*n)} (out : Chain k) (mask : Vector Bool out.size) :
    (chain out mask).1=originalMaskWithCost out mask := by
  simp only [chain,chainCore_value,mul_value,sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,
    originalMaskWithCost,originalView,Nat.add_assoc]

private def chainWidth {R : Type*} [Semiring R] (n m : R) : R :=
  20*n*m+20*n+34*m+44

def chainBudget {R : Type*} [Semiring R] (n m : R) : R :=
  let W := chainWidth n m
  coreBudget n m+(BinaryRawRational.budget W+4)+4*(96*(W+2)^2+4)+5

theorem chain_paid {n : ℕ} {k : Vector ℕ (3*n)} (out : Chain k) (mask : Vector Bool out.size) :
    (chain out mask).2 ≤ chainBudget n out.size := by
  let m := out.size
  let W := chainWidth n m
  let pulled := coreFromLabels out.labels Sigma.fst mask
  let labels := mul 20 m
  let fields := [labels.1,10,pulled.1.2,4]
  have paid : pulled.2 ≤ coreBudget n m := coreFromLabels_paid out.labels Sigma.fst mask
  have labelWork : labels.2 ≤ BinaryRawRational.budget W+4 :=
    mul_paid (width_of_le (by unfold W chainWidth; omega)) (width_of_le (by unfold W chainWidth; omega))
  have total : fields.sum=20*n*m+20*n+34*m+24 := by
    simp only [fields,labels,pulled,mul_value,List.sum_cons,List.sum_nil,Nat.add_zero,chainCore_value,
      Prepared.pullbackMaskWithCost_work,originalView,m]
    ring
  have fit : fields.sum.size ≤ W := width_of_le (by rw [total]; unfold W chainWidth; omega)
  have fees := sum_paid fields fit
  change (sumMeasured fields).2 ≤ 4*(96*(W+2)^2+4)+1 at fees
  change pulled.2+labels.2+(sumMeasured fields).2+4 ≤
    coreBudget n m+(BinaryRawRational.budget W+4)+4*(96*(W+2)^2+4)+5
  omega

private def unionStep {n : ℕ} (a b : Vector Bool n) (i : Fin n) : (Bool × ℕ) × ℕ :=
  let x := BinaryVectorAccess.read a i
  let y := BinaryVectorAccess.read b i
  ((x.1 || y.1,0),x.2+y.2+2)

private def union {n : ℕ} (a b : Vector Bool n) : Vector Bool n × ℕ :=
  let built := runWithChildWork (unionStep a b)
  (built.1.1,built.2)

private theorem union_value {n : ℕ} (a b : Vector Bool n) :
    (union a b).1=Vector.ofFn (fun i : Fin n => a[i.val] || b[i.val]) := by
  simp only [union,runWithChildWork_value,unionStep,BinaryVectorAccess.read_value]

private def unionBudget {R : Type*} [Semiring R] (n : R) : R :=
  childCeiling n 0 (2*BinaryVectorAccess.budget n+2)

private theorem union_paid {n : ℕ} (a b : Vector Bool n) : (union a b).2 ≤ unionBudget n := by
  apply (runWithChildWork_paid (unionStep a b) (fun _ => le_rfl) (fun i => ?_)).trans (childBudget_le _ _ _)
  have left := BinaryVectorAccess.read_paid a i (size_le_self n)
  have right := BinaryVectorAccess.read_paid b i (size_le_self n)
  change (BinaryVectorAccess.read a i).2+(BinaryVectorAccess.read b i).2+2 ≤ _
  omega

private def coreKey {n : ℕ} (v : Fin n) : Fin (3*n) := encodePort (TerminalPorts.core v)

def heavy {n : ℕ} (out : Residual n) (mask : Vector Bool out.size) : (Vector Bool n × ℕ) × ℕ :=
  let pulled := coreFromLabels out.labels coreKey mask
  let merged := union out.heavy pulled.1.1
  let labels := mul 20 out.size
  let complements := mul 12 n
  let work := sumMeasured [labels.1,10,pulled.1.2,complements.1,16]
  ((merged.1,work.1),pulled.2+merged.2+labels.2+complements.2+work.2+5)

private theorem heavyCore_value {n : ℕ} (out : Residual n) (mask : Vector Bool out.size) :
    (coreFromLabels out.labels coreKey mask).1=(liftView out).pullbackMaskWithCost mask :=
  coreFromLabels_value (liftView out) out.labels coreKey (fun i => by
    simp only [liftView,Vector.getElem_map,coreKey]) mask

theorem heavy_value {n : ℕ} (out : Residual n) (mask : Vector Bool out.size) :
    (heavy out mask).1=combinedMaskWithCost out mask := by
  simp only [heavy,heavyCore_value,union_value,mul_value,sum_value,List.sum_cons,List.sum_nil,
    Nat.add_zero,combinedMaskWithCost,liftView,Nat.add_assoc]

private def heavyWidth {R : Type*} [Semiring R] (n m : R) : R :=
  20*n*m+32*n+34*m+56

def heavyBudget {R : Type*} [Semiring R] (n m : R) : R :=
  let W := heavyWidth n m
  coreBudget n m+unionBudget n+2*(BinaryRawRational.budget W+4)+5*(96*(W+2)^2+4)+6

theorem heavy_paid {n : ℕ} (out : Residual n) (mask : Vector Bool out.size) :
    (heavy out mask).2 ≤ heavyBudget n out.size := by
  let m := out.size
  let W := heavyWidth n m
  let pulled := coreFromLabels out.labels coreKey mask
  let merged := union out.heavy pulled.1.1
  let labels := mul 20 m
  let complements := mul 12 n
  let fields := [labels.1,10,pulled.1.2,complements.1,16]
  have paid : pulled.2 ≤ coreBudget n m := coreFromLabels_paid out.labels coreKey mask
  have flags : merged.2 ≤ unionBudget n := union_paid out.heavy pulled.1.1
  have labelWork : labels.2 ≤ BinaryRawRational.budget W+4 :=
    mul_paid (width_of_le (by unfold W heavyWidth; omega)) (width_of_le (by unfold W heavyWidth; omega))
  have complementWork : complements.2 ≤ BinaryRawRational.budget W+4 :=
    mul_paid (width_of_le (by unfold W heavyWidth; omega)) (width_of_le (by unfold W heavyWidth; omega))
  have total : fields.sum=20*n*m+32*n+34*m+36 := by
    simp only [fields,labels,complements,pulled,mul_value,List.sum_cons,List.sum_nil,Nat.add_zero,
      heavyCore_value,Prepared.pullbackMaskWithCost_work,liftView,m]
    ring
  have fit : fields.sum.size ≤ W := width_of_le (by rw [total]; unfold W heavyWidth; omega)
  have fees := sum_paid fields fit
  change (sumMeasured fields).2 ≤ 5*(96*(W+2)^2+4)+1 at fees
  change pulled.2+merged.2+labels.2+complements.2+(sumMeasured fields).2+5 ≤
    coreBudget n m+unionBudget n+2*(BinaryRawRational.budget W+4)+5*(96*(W+2)^2+4)+6
  omega

attribute [local gcongr] MeasuredVertexPullbacks.coreBudget_mono

theorem chainBudget_mono {n n' m m' : ℕ} (rows : n ≤ n') (slots : m ≤ m') :
    chainBudget n m ≤ chainBudget n' m' := by
  unfold chainBudget chainWidth BinaryRawRational.budget
  dsimp only
  gcongr

theorem heavyBudget_mono {n n' m m' : ℕ} (rows : n ≤ n') (slots : m ≤ m') :
    heavyBudget n m ≤ heavyBudget n' m' := by
  unfold heavyBudget heavyWidth unionBudget childCeiling BinaryVectorAccess.budget BinaryRawRational.budget
  dsimp only
  gcongr

theorem chainBudget_eval (n m : Polynomial ℕ) (x : ℕ) :
    (chainBudget n m).eval x=chainBudget (n.eval x) (m.eval x) := by
  simp only [chainBudget,chainWidth,MeasuredVertexPullbacks.coreBudget_eval,BinaryRawRational.budget,
    eval_add,eval_mul,eval_pow,eval_ofNat]

theorem heavyBudget_eval (n m : Polynomial ℕ) (x : ℕ) :
    (heavyBudget n m).eval x=heavyBudget (n.eval x) (m.eval x) := by
  simp only [heavyBudget,heavyWidth,unionBudget,childCeiling,MeasuredVertexPullbacks.coreBudget_eval,
    BinaryVectorAccess.budget,BinaryRawRational.budget,eval_add,eval_mul,eval_pow,eval_ofNat,eval_zero,eval_one]

def uniformBudget {R : Type*} [Semiring R] (n : R) : R := chainBudget n (6*n)

theorem uniformBudget_mono {n m : ℕ} (size : n ≤ m) : uniformBudget n ≤ uniformBudget m :=
  chainBudget_mono size (Nat.mul_le_mul_left 6 size)

def budget {R : Type*} [Semiring R] (n : R) : R := uniformBudget (4*n^2)+heavyBudget n n

theorem budget_mono {n m : ℕ} (size : n ≤ m) : budget n ≤ budget m :=
  Nat.add_le_add (uniformBudget_mono (by gcongr)) (heavyBudget_mono size size)

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,uniformBudget,chainBudget_eval,heavyBudget_eval,eval_add,eval_mul,eval_pow,eval_ofNat]

end DirectedFlowCutGap.MeasuredFinalPullbacks
