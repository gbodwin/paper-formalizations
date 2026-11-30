import DirectedFlowCutGap.AddressedProjectionPullbacks
import DirectedFlowCutGap.MeasuredFinalPullbacks

/-! The final uniform and heavy projections use addressed label and bit
reads, retaining their exact former masks and reference fees. -/
namespace DirectedFlowCutGap.AddressedFinalPullbacks

open Polynomial EncodedUniformChain
open EncodedUniformOutput (originalView originalMaskWithCost)
open EncodedHeavyVertexPreparation (Residual liftView combinedMaskWithCost)
open EncodedUnitCostPreparation (Prepared)
open EncodedPortPreparation (encodePort)
open CachedScalarRead (sumMeasured sum_value sum_paid)
open BinaryNaturalOperations (mul mul_value mul_paid size_le_self)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childCeiling childBudget_le)

private theorem size_of_le {u B : ℕ} (fits : u ≤ B) : u.size ≤ B :=
  (size_le_self u).trans fits

def chain {n : ℕ} {k : Vector ℕ (3*n)} (out : Chain k) (mask : Vector Bool out.size) :
    (Vector Bool n × ℕ) × ℕ :=
  let picked := AddressedProjectionPullbacks.core out.labels Sigma.fst mask
  let labels := mul 20 out.size
  let work := sumMeasured [labels.1,10,picked.1.2,4]
  ((picked.1.1,work.1),picked.2+labels.2+work.2+4)

private theorem chainCore_value {n : ℕ} {k : Vector ℕ (3*n)} (out : Chain k) (mask : Vector Bool out.size) :
    (AddressedProjectionPullbacks.core out.labels Sigma.fst mask).1=(originalView out).pullbackMaskWithCost mask :=
  (AddressedProjectionPullbacks.core_value out.labels Sigma.fst mask).trans
    (BinaryMaskProjections.coreFromLabels_value (originalView out) out.labels Sigma.fst
      (fun i => by simp only [originalView,Vector.getElem_map]) mask 0)

theorem chain_value {n : ℕ} {k : Vector ℕ (3*n)} (out : Chain k) (mask : Vector Bool out.size) :
    (chain out mask).1=originalMaskWithCost out mask := by
  simp only [chain,chainCore_value,mul_value,sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,
    originalMaskWithCost,originalView,Nat.add_assoc]

private def chainWidth {R : Type*} [Semiring R] (n m : R) : R := 20*n*m+20*n+34*m+44

def chainBudget {R : Type*} [Semiring R] (n m : R) : R :=
  let W := chainWidth n m
  AddressedProjectionPullbacks.budget n m 20+(BinaryRawRational.budget W+4)+4*(96*(W+2)^2+4)+5

theorem chain_paid {n : ℕ} {k : Vector ℕ (3*n)} (out : Chain k) (mask : Vector Bool out.size) :
    (chain out mask).2 ≤ chainBudget n out.size := by
  let m := out.size
  let W := chainWidth n m
  let picked := AddressedProjectionPullbacks.core out.labels Sigma.fst mask
  let labels := mul 20 m
  let terms := [labels.1,10,picked.1.2,4]
  have cost : picked.2 ≤ AddressedProjectionPullbacks.budget n m 20 :=
    AddressedProjectionPullbacks.core_paid out.labels Sigma.fst mask
  have encoded : labels.2 ≤ BinaryRawRational.budget W+4 :=
    mul_paid (size_of_le (by unfold W chainWidth; omega)) (size_of_le (by unfold W chainWidth; omega))
  have total : terms.sum=20*n*m+20*n+34*m+24 := by
    simp only [terms,labels,picked,mul_value,List.sum_cons,List.sum_nil,Nat.add_zero,chainCore_value,
      Prepared.pullbackMaskWithCost_work,originalView,m]
    ring
  have fit : terms.sum.size ≤ W := size_of_le (by rw [total]; unfold W chainWidth; omega)
  have paid := sum_paid terms fit
  change (sumMeasured terms).2 ≤ 4*(96*(W+2)^2+4)+1 at paid
  change picked.2+labels.2+(sumMeasured terms).2+4 ≤
    AddressedProjectionPullbacks.budget n m 20+(BinaryRawRational.budget W+4)+4*(96*(W+2)^2+4)+5
  omega

private def unionStep {n : ℕ} (first second : CachedReferenceExecution.FastState 1) (i : Fin n) :
    (Bool × ℕ) × ℕ :=
  let a := AddressedFlagVector.readRetained first i
  let b := AddressedFlagVector.readRetained second i
  ((a.1 || b.1,0),a.2+b.2+4)

private def union {n : ℕ} (a b : Vector Bool n) : Vector Bool n × ℕ :=
  let first := AddressedFlagVector.packRetained a []
  let second := AddressedFlagVector.packRetained b []
  let filled := runWithChildWork (unionStep first.1 second.1)
  (filled.1.1,first.2+second.2+filled.2+8)

private theorem union_value {n : ℕ} (a b : Vector Bool n) :
    (union a b).1=Vector.ofFn (fun i : Fin n => a[i.val] || b[i.val]) := by
  simp only [union,runWithChildWork_value,unionStep,AddressedFlagVector.readRetained_pack,
    AddressedFlagVector.read_value]

private def unionBudget {R : Type*} [Semiring R] (n : R) : R :=
  2*AddressedFlagVector.packBudget n+childCeiling n 0 (2*AddressedFlagVector.readBudget n+4)+8

private theorem union_paid {n : ℕ} (a b : Vector Bool n) : (union a b).2 ≤ unionBudget n := by
  let sa := AddressedFlagVector.packRetained a []
  let sb := AddressedFlagVector.packRetained b []
  have aPaid : sa.2 ≤ AddressedFlagVector.packBudget n := AddressedFlagVector.pack_paid a []
  have bPaid : sb.2 ≤ AddressedFlagVector.packBudget n := AddressedFlagVector.pack_paid b []
  have rowPaid (i : Fin n) : (unionStep sa.1 sb.1 i).2 ≤ 2*AddressedFlagVector.readBudget n+4 := by
    unfold unionStep
    dsimp only [sa,sb]
    rw [AddressedFlagVector.readRetained_pack,AddressedFlagVector.readRetained_pack]
    have first := AddressedFlagVector.read_paid a [] i
    have second := AddressedFlagVector.read_paid b [] i
    omega
  have fill : (runWithChildWork (m := n) (unionStep sa.1 sb.1)).2 ≤
      childCeiling n 0 (2*AddressedFlagVector.readBudget n+4) :=
    (runWithChildWork_paid (unionStep sa.1 sb.1) (fun _ => le_rfl) rowPaid).trans (childBudget_le ..)
  change sa.2+sb.2+(runWithChildWork (m := n) (unionStep sa.1 sb.1)).2+8 ≤
    2*AddressedFlagVector.packBudget n+childCeiling n 0 (2*AddressedFlagVector.readBudget n+4)+8
  omega

private def coreKey {n : ℕ} (v : Fin n) : Fin (3*n) := encodePort (TerminalPorts.core v)

def heavy {n : ℕ} (out : Residual n) (mask : Vector Bool out.size) : (Vector Bool n × ℕ) × ℕ :=
  let picked := AddressedProjectionPullbacks.core out.labels coreKey mask
  let included := union out.heavy picked.1.1
  let labels := mul 20 out.size
  let complements := mul 12 n
  let work := sumMeasured [labels.1,10,picked.1.2,complements.1,16]
  ((included.1,work.1),picked.2+included.2+labels.2+complements.2+work.2+5)

private theorem heavyCore_value {n : ℕ} (out : Residual n) (mask : Vector Bool out.size) :
    (AddressedProjectionPullbacks.core out.labels coreKey mask).1=(liftView out).pullbackMaskWithCost mask :=
  (AddressedProjectionPullbacks.core_value out.labels coreKey mask).trans
    (BinaryMaskProjections.coreFromLabels_value (liftView out) out.labels coreKey
      (fun i => by simp only [liftView,Vector.getElem_map,coreKey]) mask 0)

theorem heavy_value {n : ℕ} (out : Residual n) (mask : Vector Bool out.size) :
    (heavy out mask).1=combinedMaskWithCost out mask := by
  simp only [heavy,heavyCore_value,union_value,mul_value,sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,
    combinedMaskWithCost,liftView,Nat.add_assoc]

private def heavyWidth {R : Type*} [Semiring R] (n m : R) : R := 20*n*m+32*n+34*m+56

def heavyBudget {R : Type*} [Semiring R] (n m : R) : R :=
  let W := heavyWidth n m
  AddressedProjectionPullbacks.budget n m 20+unionBudget n+2*(BinaryRawRational.budget W+4)+5*(96*(W+2)^2+4)+6

theorem heavy_paid {n : ℕ} (out : Residual n) (mask : Vector Bool out.size) :
    (heavy out mask).2 ≤ heavyBudget n out.size := by
  let m := out.size
  let W := heavyWidth n m
  let picked := AddressedProjectionPullbacks.core out.labels coreKey mask
  let included := union out.heavy picked.1.1
  let labels := mul 20 m
  let complements := mul 12 n
  let terms := [labels.1,10,picked.1.2,complements.1,16]
  have cost : picked.2 ≤ AddressedProjectionPullbacks.budget n m 20 :=
    AddressedProjectionPullbacks.core_paid out.labels coreKey mask
  have flags : included.2 ≤ unionBudget n := union_paid _ _
  have labelFee : labels.2 ≤ BinaryRawRational.budget W+4 :=
    mul_paid (size_of_le (by unfold W heavyWidth; omega)) (size_of_le (by unfold W heavyWidth; omega))
  have complementFee : complements.2 ≤ BinaryRawRational.budget W+4 :=
    mul_paid (size_of_le (by unfold W heavyWidth; omega)) (size_of_le (by unfold W heavyWidth; omega))
  have total : terms.sum=20*n*m+32*n+34*m+36 := by
    simp only [terms,labels,complements,picked,mul_value,List.sum_cons,List.sum_nil,Nat.add_zero,
      heavyCore_value,Prepared.pullbackMaskWithCost_work,liftView,m]
    ring
  have fit : terms.sum.size ≤ W := size_of_le (by rw [total]; unfold W heavyWidth; omega)
  have paid := sum_paid terms fit
  change (sumMeasured terms).2 ≤ 5*(96*(W+2)^2+4)+1 at paid
  change picked.2+included.2+labels.2+complements.2+(sumMeasured terms).2+5 ≤
    AddressedProjectionPullbacks.budget n m 20+unionBudget n+2*(BinaryRawRational.budget W+4)+5*(96*(W+2)^2+4)+6
  omega

theorem chainBudget_mono {n n' m m' : ℕ} (rows : n ≤ n') (entries : m ≤ m') :
    chainBudget n m ≤ chainBudget n' m' := by
  have base := AddressedProjectionPullbacks.budget_mono (per := 20) rows entries
  unfold chainBudget chainWidth BinaryRawRational.budget
  dsimp only
  gcongr

theorem heavyBudget_mono {n n' m m' : ℕ} (rows : n ≤ n') (entries : m ≤ m') :
    heavyBudget n m ≤ heavyBudget n' m' := by
  have base := AddressedProjectionPullbacks.budget_mono (per := 20) rows entries
  have first := AddressedFlagVector.packBudget_mono rows
  have second := AddressedFlagVector.readBudget_mono rows
  unfold heavyBudget heavyWidth unionBudget childCeiling BinaryRawRational.budget
  dsimp only
  gcongr

theorem chainBudget_eval (n m : Polynomial ℕ) (x : ℕ) :
    (chainBudget n m).eval x=chainBudget (n.eval x) (m.eval x) := by
  simp only [chainBudget,chainWidth,AddressedProjectionPullbacks.budget_eval,BinaryRawRational.budget,
    eval_add,eval_mul,eval_pow,eval_ofNat]

theorem heavyBudget_eval (n m : Polynomial ℕ) (x : ℕ) :
    (heavyBudget n m).eval x=heavyBudget (n.eval x) (m.eval x) := by
  simp only [heavyBudget,heavyWidth,unionBudget,childCeiling,AddressedProjectionPullbacks.budget_eval,
    AddressedFlagVector.packBudget_eval,AddressedFlagVector.readBudget_eval,BinaryRawRational.budget,
    eval_add,eval_mul,eval_pow,eval_ofNat,eval_zero,eval_one]

def uniformBudget {R : Type*} [Semiring R] (n : R) : R := chainBudget n (6*n)

theorem uniformBudget_mono {n m : ℕ} (fit : n ≤ m) : uniformBudget n ≤ uniformBudget m :=
  chainBudget_mono fit (Nat.mul_le_mul_left 6 fit)

def finalBudget {R : Type*} [Semiring R] (n : R) : R :=
  uniformBudget (4*n^2)+heavyBudget n n

theorem finalBudget_mono {n m : ℕ} (fit : n ≤ m) : finalBudget n ≤ finalBudget m :=
  Nat.add_le_add (uniformBudget_mono (by gcongr)) (heavyBudget_mono fit fit)

theorem finalBudget_eval (n : Polynomial ℕ) (x : ℕ) : (finalBudget n).eval x=finalBudget (n.eval x) := by
  simp only [finalBudget,uniformBudget,chainBudget_eval,heavyBudget_eval,eval_add,eval_mul,eval_pow,eval_ofNat]

end DirectedFlowCutGap.AddressedFinalPullbacks
