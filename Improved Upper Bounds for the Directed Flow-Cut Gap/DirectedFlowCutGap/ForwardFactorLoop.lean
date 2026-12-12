import DirectedFlowCutGap.DeferredLiftDraw

/-! Execute an ascending first-success search using a binary countdown
and an ascending binary parameter. Stop immediately on success. -/
namespace DirectedFlowCutGap.ForwardFactorLoop

open BinaryArithmetic
open BinaryNaturalView (encode decode encode_bits decode_value)
open RationalCheckedFactorScan (scan)
open MeasuredSearchScan (reached)

variable {β : Type}

def loop (trial : ℕ → Option β × ℕ) (left prev : Bits) (paid : ℕ) :
    Option (ℕ × β) × ℕ :=
  if done : (isZero left).1 then (none,paid+(isZero left).2+1)
  else
    let down := predecessor left
    let up := addCanonical prev [true]
    let index := decode up.1
    let step := trial index.1
    let next := paid+step.2+((isZero left).2+down.2+up.2+index.2+7)
    match step.1 with
    | none => loop trial down.1 up.1 next
    | some x => (some (index.1,x),next+2)
termination_by value left
decreasing_by
  have h : value left ≠ 0 := fun h => done ((isZero_spec left).1.mpr h)
  simp only [predecessor_spec]
  omega

def run (trial : ℕ → Option β × ℕ) (n : ℕ) : Option (ℕ × β) × ℕ :=
  let bound := encode n
  loop trial bound.1 [] (bound.2+1)

def fee (n a : ℕ) : ℕ :=
  let left := (n+1-a).bits
  let up := addCanonical (a-1).bits [true]
  (isZero left).2+(predecessor left).2+up.2+(decode up.1).2+7

def extra (n r : ℕ) : ℕ :=
  (encode n).2+3+∑ i ∈ Finset.range r, fee n (i+1)

private def billed (trial : ℕ → Option β × ℕ) (n a : ℕ) :=
  ((trial a).1,(trial a).2+fee n a)

private theorem stable (f : ℕ → Option β × ℕ) {j n : ℕ} (le : j ≤ n)
    {y : ℕ × β} (hit : (scan f j).1 = some y) : scan f n = scan f j := by
  induction n, le using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [scan,ih,hit]

private theorem down_eq (xs : Bits) : (predecessor xs).1 = (value xs-1).bits := by
  have normal : Normal (predecessor xs).1 := by
    unfold predecessor
    dsimp only
    split
    · exact .nil
    · exact (trim_spec _).1
  rw [← (predecessor_spec xs).1,normal_bits normal]

private theorem up_eq (j : ℕ) : (addCanonical j.bits [true]).1 = (j+1).bits := by
  have h := (normal_bits (trim_spec (add false j.bits [true]).1).1).symm
  change (addCanonical j.bits [true]).1 = (value (addCanonical j.bits [true]).1).bits at h
  rw [(canonical_values ..).1,value_bits] at h
  exact h

private theorem afterMiss (trial : ℕ → Option β × ℕ) (n j : ℕ) (le : j ≤ n)
    (miss : (scan (billed trial n) j).1 = none) :
    let prev := scan (billed trial n) j
    let final := scan (billed trial n) n
    loop trial (n-j).bits j.bits ((encode n).2+1+prev.2) =
      (final.1,(encode n).2+1+final.2+2) := by
  dsimp only
  rw [loop]
  by_cases last : n = j
  · subst j
    rw [miss,Nat.sub_self]
    simp [isZero]
  have active : ¬ (isZero (n-j).bits).1 = true := by
    rw [(isZero_spec _).1,value_bits]
    omega
  rw [dite_eq_right active]
  have next : (n-j)-1 = n-(j+1) := by omega
  have index : (decode (addCanonical j.bits [true]).1).1 = j+1 := by
    rw [decode_value,up_eq,value_bits]
  have step : scan (billed trial n) (j+1) =
      ((trial (j+1)).1.map (fun x => (j+1,x)),
       (scan (billed trial n) j).2+((trial (j+1)).2+fee n (j+1))) := by
    rw [scan,miss]; rfl
  have charge : fee n (j+1) = (isZero (n-j).bits).2+(predecessor (n-j).bits).2+
      (addCanonical j.bits [true]).2+(decode (addCanonical j.bits [true]).1).2+7 := by
    simp [fee]
  simp only [index,← charge]
  cases answer : (trial (j+1)).1 with
  | none =>
    have again := afterMiss trial n (j+1) (by omega) (by rw [step,answer]; rfl)
    dsimp only at again
    rw [step] at again
    simp only [down_eq,value_bits,next,up_eq,Nat.add_assoc] at again ⊢
    exact again
  | some x =>
    have done : (scan (billed trial n) (j+1)).1 = some (j+1,x) := by rw [step,answer]; rfl
    rw [stable _ (by omega : j+1 ≤ n) done, step,answer]
    simp only [Option.map_some,Nat.add_assoc]
termination_by n-j

theorem run_eq (trial : ℕ → Option β × ℕ) (n : ℕ) :
    let ref := scan trial n
    run trial n = (ref.1,ref.2+extra n (reached ref.1 n)) := by
  have h := afterMiss trial n 0 (Nat.zero_le _) rfl
  have sum := RowPreparedScan.scan_add (billed trial n) trial (fee n) (fun _ => rfl) n
  simp only [scan,Nat.sub_zero,show Nat.bits 0 = [] from rfl,Nat.add_zero,sum] at h
  rw [run,encode_bits,h]
  dsimp only [extra]
  congr 1
  omega

end DirectedFlowCutGap.ForwardFactorLoop
