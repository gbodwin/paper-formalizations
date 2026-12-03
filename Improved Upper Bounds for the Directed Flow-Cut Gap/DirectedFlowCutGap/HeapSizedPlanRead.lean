import DirectedFlowCutGap.HeapSizedListRead
import DirectedFlowCutGap.RelocatedReadPlan

/-! The binary plan reader can use the actual live heap extent for its
list and word traversals once the dispatcher has halted. -/
namespace DirectedFlowCutGap.HeapSizedPlanRead

open DispatchCore RelocatedReadList PhysicalCoverReader FractionalCoverRawCore
open BinaryArithmetic (Bits)

private def Preserves {A : Type} (first later : Option A) : Prop :=
  ∀ a, first = some a → later = some a

private theorem bind_preserves {A B : Type} {first later : Option A} {use retry : A → Option B}
    (same : Preserves first later) (next : ∀ a, Preserves (use a) (retry a)) :
    Preserves (first.bind use) (later.bind retry) := by
  intro answer observed
  cases choice : first with
  | none => simp [choice] at observed
  | some a =>
    rw [choice,Option.bind_some] at observed
    rw [same a choice,Option.bind_some]
    exact next a answer observed

private theorem map_preserves {A B : Type} {first later : Option A} (f : A → B)
    (same : Preserves first later) : Preserves (first.map f) (later.map f) := by
  intro answer observed
  cases choice : first with
  | none => simp [choice] at observed
  | some a => simpa only [same a choice,choice] using observed

private theorem word_preserves (heap : Array Cell) (fuel root : Nat) :
    Preserves (readWord heap fuel root) (readWord heap heap.size root) :=
  fun _ found => HeapSizedListRead.readList_transfer found (fun _ _ => id)

private theorem fraction_preserves (heap : Array Cell) (fuel root : Nat) :
    Preserves
      (withPair heap root fun a b => (readWord heap fuel a).bind fun num =>
        (readWord heap fuel b).bind fun den => (BinaryRational.fromBits num den).1)
      (withPair heap root fun a b => (readWord heap heap.size a).bind fun num =>
        (readWord heap heap.size b).bind fun den => (BinaryRational.fromBits num den).1) := by
  intro value reached
  apply withPair_success _ reached
  intro a b found
  exact bind_preserves (word_preserves heap fuel a)
    (fun _ => bind_preserves (word_preserves heap fuel b) (fun _ _ => id)) value found

private theorem row_preserves {n : Nat} (heap : Array Cell) (fuel root : Nat)
    (finish : List BinaryRational.Fraction → Option (RawRow n)) :
    Preserves
      (withPair heap root fun _ next => withPair heap next fun best _ =>
        (readList heap (fun r => withPair heap r fun a b =>
          (readWord heap fuel a).bind fun num => (readWord heap fuel b).bind fun den =>
          (BinaryRational.fromBits num den).1) fuel best).bind finish)
      (withPair heap root fun _ next => withPair heap next fun best _ =>
        (readList heap (fun r => withPair heap r fun a b =>
          (readWord heap heap.size a).bind fun num => (readWord heap heap.size b).bind fun den =>
          (BinaryRational.fromBits num den).1) heap.size best).bind finish) := by
  intro value reached
  apply withPair_success _ reached
  intro _ next found
  apply withPair_success _ found
  intro best _ items
  exact bind_preserves
    (fun _ observed => HeapSizedListRead.readList_transfer observed (fraction_preserves heap fuel))
    (fun _ _ => id) value items

theorem plan_transfer {heap : Array Cell} {n fuel root : Nat} {out : Plan n}
    (found : RelocatedReadPlan.read n heap fuel root = some out) :
    RelocatedReadPlan.read n heap heap.size root = some out := by
  cases start : heap[root]? with
  | none => simp only [RelocatedReadPlan.read,start,reduceCtorEq] at found
  | some rootCell =>
    cases rootCell with
    | nil => simpa only [RelocatedReadPlan.read,start] using found
    | flag => simp only [RelocatedReadPlan.read,start,reduceCtorEq] at found
    | pair tag body =>
      cases code : heap[tag]? with
      | none => simp only [RelocatedReadPlan.read,start,code,reduceCtorEq] at found
      | some tagCell =>
        cases tagCell with
        | pair => simp only [RelocatedReadPlan.read,start,code,reduceCtorEq] at found
        | nil =>
          simp only [RelocatedReadPlan.read,start,code] at found ⊢
          apply map_preserves Plan.covers _ out found
          intro rows seen
          apply HeapSizedListRead.readList_transfer seen
          intro addr value previous
          exact row_preserves heap fuel addr _ value previous
        | flag bit =>
          cases bit
          · simp only [RelocatedReadPlan.read,start,code] at found ⊢
            apply withPair_success _ found
            intro a b resolved
            exact bind_preserves (word_preserves heap fuel a)
              (fun _ => bind_preserves (word_preserves heap fuel b) (fun _ _ => id)) out resolved
          · simp only [RelocatedReadPlan.read,start,code] at found ⊢
            exact bind_preserves (word_preserves heap fuel body) (fun _ _ => id) out found

def read (n : Nat) (heap : Array Cell) (root : Nat) : PhysicalCoverAccess.Read (Plan n) :=
  RelocatedReadPlan.readCached n heap heap.size root

theorem read_value {heap : Array Cell} {n fuel root : Nat} {out : Plan n}
    (found : RelocatedReadPlan.read n heap fuel root = some out) : (read n heap root).1 = some out := by
  rw [read,RelocatedReadPlan.readCached_eq,RelocatedReadPlan.readCopied_value]
  exact plan_transfer found

theorem read_paid (n : Nat) {heap : Array Cell} {space root : Nat}
    (fits : RelocatedRecordRead.Fits heap space) (bound : root ≤ space) :
    (read n heap root).2 ≤ RelocatedReadPlan.copiedReadWork n space heap.size := by
  rw [read, RelocatedReadPlan.readCached_eq]
  exact RelocatedReadPlan.readCopied_work n fits _ bound

end DirectedFlowCutGap.HeapSizedPlanRead
