import DirectedFlowCutGap.BinaryVectorAccess
import DirectedFlowCutGap.BinaryNaturalOperations
import DirectedFlowCutGap.RetainedSurvivorEnumeration

/-! Preserve the ordered survivor list while charging the checked read of
each retained Boolean flag. Return the earlier fee beside the measured work. -/
namespace DirectedFlowCutGap.MeasuredSurvivorEnumeration

open RetainedSurvivorEnumeration (Survivor)
open BinaryNaturalOperations (add add_value add_paid mul mul_value mul_paid size_le_self)

private def scan {m : ℕ} (flags : Vector Bool m) : List (Fin m) → List (Survivor flags) × ℕ
  | [] => ([],1)
  | i::rest =>
    let saved := scan flags rest
    let flag := BinaryVectorAccess.read flags i
    if survives : flag.1=false then
      (⟨i,by simpa only [flag,BinaryVectorAccess.read_value] using survives⟩::saved.1,saved.2+flag.2+8)
    else (saved.1,saved.2+flag.2+8)

private theorem scan_value {m : ℕ} (flags : Vector Bool m) (indices : List (Fin m)) :
    (scan flags indices).1=(RetainedSurvivorEnumeration.scan flags indices).1 := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    cases flag : flags[i.val] <;> simp [scan,RetainedSurvivorEnumeration.scan,flag,ih]

private theorem scan_paid {m : ℕ} (flags : Vector Bool m) (indices : List (Fin m)) :
    (scan flags indices).2 ≤ indices.length*(BinaryVectorAccess.budget m+8)+1 := by
  induction indices with
  | nil => simp only [scan,List.length_nil,Nat.zero_mul,Nat.zero_add,le_rfl]
  | cons i rest ih =>
    have paid := BinaryVectorAccess.read_paid flags i (size_le_self m)
    have actual : (scan flags (i::rest)).2=(scan flags rest).2+(BinaryVectorAccess.read flags i).2+8 := by
      rw [scan]
      split <;> rfl
    rw [actual,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def run {m : ℕ} (flags : Vector Bool m) : (List (Survivor flags) × ℕ) × ℕ :=
  let kept := scan flags (List.finRange m)
  let scaled := mul 7 m
  let fee := add scaled.1 1
  ((kept.1,fee.1),kept.2+scaled.2+fee.2+10*m+12)

theorem run_value {m : ℕ} (flags : Vector Bool m) :
    (run flags).1=RetainedSurvivorEnumeration.scan flags (List.finRange m) := by
  have fee : (RetainedSurvivorEnumeration.scan flags (List.finRange m)).2=7*m+1 := by
    simp only [RetainedSurvivorEnumeration.scan_work,List.length_finRange]
  simp only [run,scan_value,mul_value,add_value]
  rw [←fee]

def budget {R : Type*} [Semiring R] (m : R) : R :=
  m*(BinaryVectorAccess.budget m+8)+2*(BinaryRawRational.budget (7*m+8)+4)+10*m+13

theorem run_paid {m : ℕ} (flags : Vector Bool m) : (run flags).2 ≤ budget m := by
  let W := 7*m+8
  have size {x : ℕ} (fit : x ≤ W) : x.size ≤ W := (size_le_self x).trans fit
  have unfolded := scan_paid flags (List.finRange m)
  rw [List.length_finRange] at unfolded
  have scaled := mul_paid (size (x:=7) (by unfold W; omega)) (size (x:=m) (by unfold W; omega))
  have fee := add_paid (a:=(mul 7 m).1)
    (size (by rw [mul_value]; unfold W; omega)) (size (x:=1) (by unfold W; omega))
  change (scan flags (List.finRange m)).2+(mul 7 m).2+(add (mul 7 m).1 1).2+10*m+12 ≤ _
  unfold budget
  change _ ≤ m*(BinaryVectorAccess.budget m+8)+2*(BinaryRawRational.budget W+4)+10*m+13
  omega

theorem budget_mono {m N : ℕ} (size : m ≤ N) : budget m ≤ budget N := by
  unfold budget BinaryVectorAccess.budget BinaryRawRational.budget
  gcongr

theorem budget_eval (m : Polynomial ℕ) (x : ℕ) : (budget m).eval x=budget (m.eval x) := by
  simp only [budget,BinaryVectorAccess.budget,BinaryRawRational.budget,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one]

end DirectedFlowCutGap.MeasuredSurvivorEnumeration
