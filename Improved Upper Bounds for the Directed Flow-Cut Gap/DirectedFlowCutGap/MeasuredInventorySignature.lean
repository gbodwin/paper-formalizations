import DirectedFlowCutGap.UniformInventorySignatures
import DirectedFlowCutGap.BinaryArithmetic

/-! Canonical binary words for each marginal count. The fee covers the
binary increments and the branch at each already available Boolean. -/
namespace DirectedFlowCutGap.MeasuredInventorySignature

open scoped BigOperators
open BinaryArithmetic (Bits value addCanonical canonical_values canonical_charges)

def count {C : Type} (test : C → Bool) : List C → Bits × Nat
  | [] => ([],0)
  | cut::tail =>
    let prior := count test tail
    if test cut then
      let increment := addCanonical prior.1 [true]
      (increment.1,prior.2+increment.2+1)
    else (prior.1,prior.2+1)

def countBudget (T : Nat) : Nat := T*(32*(T.size+2)+1)

theorem count_spec {C : Type} (test : C → Bool) (L : List C) :
    value (count test L).1 = L.countP test ∧
      (count test L).1.length = (L.countP test).size ∧ (count test L).2 ≤ countBudget L.length := by
  induction L with
  | nil => simp [count,countBudget,BinaryArithmetic.value]
  | cons cut tail ih =>
    obtain ⟨valueBefore,widthBefore,paidBefore⟩ := ih
    let prior := count test tail
    let B := (tail.length+1).size
    have width : prior.1.length ≤ B := widthBefore.le.trans (Nat.size_le_size
      (List.countP_le_length.trans (Nat.le_succ _)))
    have tailWidth : tail.length.size ≤ B := Nat.size_le_size (Nat.le_succ _)
    have oldBudget : prior.2 ≤ tail.length*(32*(B+2)+1) :=
      paidBefore.trans (Nat.mul_le_mul_left _ (by omega))
    have oneFits : 1 ≤ B := by
      change 1 ≤ (tail.length+1).size
      exact Nat.succ_le_iff.mpr (Nat.size_pos.mpr (by omega))
    by_cases selected : test cut = true
    · have numeric := canonical_values prior.1 [true]
      have arithmetic := (canonical_charges (B := B) (ys := [true]) width (by simpa using oneFits)).1
      have next : value (addCanonical prior.1 [true]).1 = tail.countP test+1 := by
        simpa [BinaryArithmetic.value,valueBefore,prior] using numeric.1
      have nextWidth : (addCanonical prior.1 [true]).1.length = (tail.countP test+1).size := by
        simpa [BinaryArithmetic.value,valueBefore,prior] using numeric.2.2.1
      simp only [count,selected,ite_true,List.countP_cons,List.length_cons,countBudget]
      refine ⟨next,nextWidth,?_⟩
      change prior.2+(addCanonical prior.1 [true]).2+1 ≤ (tail.length+1)*(32*(B+2)+1)
      rw [Nat.add_mul,one_mul]
      omega
    · have declined := Bool.eq_false_iff.mpr selected
      simp only [count,declined,Bool.false_eq_true,ite_false,List.countP_cons,List.length_cons,countBudget]
      refine ⟨valueBefore,widthBefore,?_⟩
      change prior.2+1 ≤ (tail.length+1)*(32*(B+2)+1)
      rw [Nat.add_mul,one_mul]
      omega

def keys {C : Type} {k : Nat} (present : C → Fin k → Bool) (L : List C) : Vector Bits k × Nat :=
  let counts := Vector.ofFn fun i => count (fun cut => present cut i) L
  (counts.map Prod.fst,(counts.toList.map Prod.snd).sum)

theorem keys_spec {C : Type} {k : Nat} (present : C → Fin k → Bool) (L : List C) :
    (keys present L).1.map value = UniformInventorySignatures.signature present L ∧
      (∀ i : Fin k, (keys present L).1[i.val].length ≤ L.length.size) ∧
      (keys present L).2 ≤ k*countBudget L.length := by
  constructor
  · apply Vector.ext
    intro i term
    simp only [keys,Vector.getElem_map,Vector.getElem_ofFn,UniformInventorySignatures.signature]
    exact (count_spec (fun cut => present cut ⟨i,term⟩) L).1
  · constructor
    · intro i
      simp only [keys,Vector.getElem_map,Vector.getElem_ofFn]
      exact (count_spec (fun cut => present cut i) L).2.1.le.trans (Nat.size_le_size List.countP_le_length)
    · simp only [keys,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn]
      calc
        _ ≤ ∑ _ : Fin k, countBudget L.length := Finset.sum_le_sum fun i _ =>
          (count_spec (fun cut => present cut i) L).2.2
        _ = _ := by simp

theorem count_canonical {C : Type} (test : C → Bool) (L : List C) :
    (count test L).1 = (L.countP test).bits := by
  have normal : BinaryArithmetic.Normal (count test L).1 := by
    induction L with
    | nil => exact BinaryArithmetic.Normal.nil
    | cons cut tail ih =>
      by_cases yes : test cut = true
      · simp only [count,yes,ite_true,addCanonical]
        exact (BinaryArithmetic.trim_spec _).1
      · simpa only [count,Bool.eq_false_iff.mpr yes,Bool.false_eq_true,ite_false] using ih
  have canonical := (BinaryArithmetic.normal_bits normal).symm
  rw [(count_spec test L).1] at canonical
  exact canonical

theorem keys_canonical {C : Type} {k : Nat} (present : C → Fin k → Bool) (L : List C) :
    (keys present L).1 = (UniformInventorySignatures.signature present L).map Nat.bits := by
  apply Vector.ext
  intro i fit
  simp only [keys,Vector.getElem_map,Vector.getElem_ofFn,UniformInventorySignatures.signature]
  exact count_canonical (fun cut => present cut ⟨i,fit⟩) L

def equalKeys {k : Nat} (left right : Vector Bits k) : Bool × Nat :=
  let checks := Vector.ofFn fun (i : Fin k) => BinaryArithmetic.compare left[i.val] right[i.val]
  (checks.toList.all BinaryArithmetic.Comparison.equal,(checks.toList.map BinaryArithmetic.Comparison.steps).sum)

theorem equalKeys_spec {k B : Nat} (left right : Vector Bits k)
    (fitsLeft : ∀ i : Fin k, left[i.val].length ≤ B) (fitsRight : ∀ i : Fin k, right[i.val].length ≤ B) :
    ((equalKeys left right).1 = true ↔ left.map value = right.map value) ∧ (equalKeys left right).2 ≤ k*(16*(B+1)) := by
  constructor
  · simp only [equalKeys,Vector.toList_ofFn,List.all_eq_true]
    constructor
    · intro all
      apply Vector.ext
      intro i fit
      have compared := all _ (List.mem_ofFn.mpr ⟨⟨i,fit⟩,rfl⟩)
      simp only [Vector.getElem_map]
      exact (BinaryArithmetic.compare_spec _ _).2.1.mp compared
    · intro same report member
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
      have valueEqual := congrArg (fun v : Vector Nat k => v[i.val]) same
      simp only [Vector.getElem_map] at valueEqual
      exact (BinaryArithmetic.compare_spec _ _).2.1.mpr valueEqual
  · simp only [equalKeys,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin k, 16*(B+1) := Finset.sum_le_sum fun i _ =>
        (BinaryArithmetic.compare_spec _ _).2.2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (max_le (fitsLeft i) (fitsRight i)) 1))
      _ = _ := by simp

end DirectedFlowCutGap.MeasuredInventorySignature
