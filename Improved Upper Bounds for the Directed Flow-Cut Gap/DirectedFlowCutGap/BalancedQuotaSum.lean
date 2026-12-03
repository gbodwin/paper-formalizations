import DirectedFlowCutGap.BinaryFractionalWalkBounds
import Mathlib.Data.List.Sort

/-! Add rationals along a balanced tree to keep intermediate bit widths
tied to the size of each reached subtree. -/
namespace DirectedFlowCutGap.BalancedQuotaSum

open scoped NNRat
open List.MergeSort.Internal (splitInTwo splitInTwo_fst splitInTwo_snd)
open BinaryRational (Fraction decode StoredBounded)
open BinaryFractionalRows (stored_raw_bound)

set_option backward.isDefEq.respectTransparency false in
def run : List Fraction → Fraction × Nat
  | [] => (BinaryRational.zero,4)
  | [a] => (a,4)
  | a::b::rest =>
    let split := splitInTwo ⟨a::b::rest,rfl⟩
    have := by simpa using split.1.2
    have := by simpa using split.2.2
    let left := run split.1.1
    let right := run split.2.1
    let total := BinaryRational.add left.1 right.1
    (total.1,left.2+right.2+total.2+16*(a::b::rest).length+8)
termination_by items => items.length

set_option backward.isDefEq.respectTransparency false in
theorem value_width (width : Nat) (items : List Fraction)
    (fits : ∀ a ∈ items, StoredBounded a width) :
    (decode (run items).1).value = (items.map fun f => (decode f).value).sum ∧
      (0 < items.length → (decode (run items).1).Bounded (items.length*(width+1)-1)) ∧
      StoredBounded (run items).1 (items.length*(width+1)+1) := by
  cases items with
  | nil =>
    simp [run, BinaryRational.zero, StoredBounded,RawNonnegativeRational.Code.value]
  | cons a tail =>
    cases tail with
    | nil =>
      have base := fits a List.mem_cons_self
      simp only [run,List.length_singleton, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,Nat.one_mul,Nat.add_sub_cancel,true_and]
      exact ⟨fun _ => stored_raw_bound base,
        BinaryFractionalWalkBounds.stored_mono base (by omega)⟩
    | cons b rest =>
      let items := a::b::rest
      let split := splitInTwo ⟨items,rfl⟩
      have leftLen := split.1.2
      have rightLen := split.2.2
      have leftSmall : split.1.1.length < items.length := by rw [leftLen]; simp [items]; omega
      have rightSmall : split.2.1.length < items.length := by rw [rightLen]; simp [items]; omega
      have leftLive : 0 < split.1.1.length := by rw [leftLen]; simp [items]
      have rightLive : 0 < split.2.1.length := by rw [rightLen]; simp [items]
      have len : split.1.1.length+split.2.1.length = items.length := by rw [leftLen,rightLen]; omega
      have leftFits : ∀ x ∈ split.1.1, StoredBounded x width := by
        intro x member
        exact fits x (List.mem_of_mem_take (by simpa only [split,splitInTwo_fst] using member))
      have rightFits : ∀ x ∈ split.2.1, StoredBounded x width := by
        intro x member
        exact fits x (List.mem_of_mem_drop (by simpa only [split,splitInTwo_snd] using member))
      obtain ⟨lv,lr,ls⟩ := value_width width split.1.1 leftFits
      obtain ⟨rv,rr,rs⟩ := value_width width split.2.1 rightFits
      let total := BinaryRational.add (run split.1.1).1 (run split.2.1).1
      have step : (run items).1 = total.1 := by
        change (run (a::b::rest)).1 = _
        rw [run]
      have size : (split.1.1.length*(width+1)-1)+(split.2.1.length*(width+1)-1)+1 =
          items.length*(width+1)-1 := by
        have lp : 1 ≤ split.1.1.length*(width+1) :=
          Nat.mul_pos leftLive (Nat.succ_pos _)
        have rp : 1 ≤ split.2.1.length*(width+1) :=
          Nat.mul_pos rightLive (Nat.succ_pos _)
        have mass := congrArg (fun n => n*(width+1)) len
        rw [Nat.add_mul] at mass
        omega
      have sums : split.1.1 ++ split.2.1 = items := by
        simp only [split,splitInTwo_fst,splitInTwo_snd,List.take_append_drop]
      change (decode (run items).1).value = _ ∧ _ ∧ _
      rw [step]
      refine ⟨?_, ?_, ?_⟩
      · rw [BinaryRational.add_decode, RawNonnegativeRational.Code.value_add, lv, rv]
        rw [← List.sum_append, ← List.map_append, sums]
      · intro _
        change (decode total.1).Bounded (items.length*(width+1)-1)
        rw [BinaryRational.add_decode, ← size]
        exact RawNonnegativeRational.Code.bounded_add (lr leftLive) (rr rightLive)
      · have stored := BinaryRational.add_stored_bounded (lr leftLive) (rr rightLive)
        have widthEq : (split.1.1.length*(width+1)-1)+(split.2.1.length*(width+1)-1)+2 ≤
            items.length*(width+1)+1 := by omega
        exact BinaryFractionalWalkBounds.stored_mono stored widthEq
termination_by items.length
decreasing_by
  all_goals simp_wf
  all_goals simp_all [List.length_cons]
  all_goals omega

private def depthBudget (width height : Nat) : Nat := 4096*(width+3)^2*4^height

private theorem depth_min (width height : Nat) : 4 ≤ depthBudget width height := by
  have power : 0 < (width+3)^2*4^height := by positivity
  unfold depthBudget
  rw [Nat.mul_assoc]
  omega

private theorem atDepth (width height : Nat) (items : List Fraction)
    (fits : ∀ a ∈ items, StoredBounded a width) (within : items.length ≤ 2^height) :
    (run items).2 ≤ depthBudget width height := by
  induction height generalizing items with
  | zero =>
    cases items with
    | nil => simpa only [run] using depth_min width 0
    | cons a rest =>
      cases rest with
      | nil => simpa only [run] using depth_min width 0
      | cons _ _ => simp at within
  | succ height ih =>
    have minDepth := depth_min width (height+1)
    cases items with
    | nil => simpa only [run] using minDepth
    | cons a rest =>
      cases rest with
      | nil => simpa only [run] using minDepth
      | cons b tail =>
        let items := a::b::tail
        let split := splitInTwo ⟨items,rfl⟩
        have reachable : items.length ≤ 2^height*2 := by simpa only [Nat.pow_succ] using within
        have leftLength : split.1.1.length ≤ 2^height := by rw [split.1.2]; omega
        have rightLength : split.2.1.length ≤ 2^height := by rw [split.2.2]; omega
        have leftFits : ∀ x ∈ split.1.1, StoredBounded x width := by
          intro x member
          exact fits x (List.mem_of_mem_take (by simpa only [split,splitInTwo_fst] using member))
        have rightFits : ∀ x ∈ split.2.1, StoredBounded x width := by
          intro x member
          exact fits x (List.mem_of_mem_drop (by simpa only [split,splitInTwo_snd] using member))
        have left := ih split.1.1 leftFits leftLength
        have right := ih split.2.1 rightFits rightLength
        have leftWidth := (value_width width split.1.1 leftFits).2.2
        have rightWidth := (value_width width split.2.1 rightFits).2.2
        let W := (2^height)*(width+1)+1
        have leftCommon : StoredBounded (run split.1.1).1 W :=
          BinaryFractionalWalkBounds.stored_mono leftWidth (by unfold W; gcongr)
        have rightCommon : StoredBounded (run split.2.1).1 W :=
          BinaryFractionalWalkBounds.stored_mono rightWidth (by unfold W; gcongr)
        let add := BinaryRational.add (run split.1.1).1 (run split.2.1).1
        have charged : add.2 ≤ 2048*(W+1)^2 := BinaryRational.add_charge leftCommon rightCommon
        have powerPos : 0 < 2^height := by positivity
        have power : 1 ≤ 2^height := powerPos
        have widthLarge : W+1 ≤ 2^height*(width+3) := by
          have pay := Nat.mul_le_mul_right 2 power
          simp only [Nat.one_mul] at pay
          calc
            W+1 = 2^height*(width+1)+2 := by unfold W; omega
            _ ≤ 2^height*(width+1)+2^height*2 := Nat.add_le_add_left pay _
            _ = 2^height*(width+3) := by ring
        have squared : (2^height)^2 = 4^height := by
          rw [← Nat.pow_mul, Nat.mul_comm height, Nat.pow_mul]
        have fee : add.2 ≤ 2048*(width+3)^2*4^height := by
          calc
            _ ≤ 2048*(W+1)^2 := charged
            _ ≤ 2048*(2^height*(width+3))^2 := by gcongr
            _ = _ := by rw [Nat.mul_pow, squared]; ring
        have denom : 2^height ≤ 4^height := Nat.pow_le_pow_left (by decide) _
        have layout : 16*items.length+8 ≤ 40*(width+3)^2*4^height := by
          have enough : 0 < 4^height := by positivity
          have square : 0 < (width+3)^2 := by positivity
          have adjust := Nat.mul_le_mul_right (4^height) (show 1 ≤ (width+3)^2 from square)
          simp only [Nat.one_mul] at adjust
          calc
            _ ≤ 40*4^height := by omega
            _ ≤ 40*((width+3)^2*4^height) := Nat.mul_le_mul_left _ adjust
            _ = _ := by ring
        have overall : (run items).2 =
            (run split.1.1).2+(run split.2.1).2+add.2+16*items.length+8 := by
          change (run (a::b::tail)).2 = _
          rw [run]
        change (run items).2 ≤ _
        rw [overall]
        have combined := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add left right) fee) layout
        refine le_trans (by omega) (combined.trans ?_)
        unfold depthBudget
        calc
          _ = 10280*((width+3)^2*4^height) := by ring
          _ ≤ 16384*((width+3)^2*4^height) := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by rw [Nat.pow_succ]; ring

def budget (count width : Nat) : Nat := 16384*(width+3)^2*(max 1 count)^2

theorem paid (width : Nat) (items : List Fraction)
    (fits : ∀ a ∈ items, StoredBounded a width) :
    (run items).2 ≤ budget items.length width := by
  have reachable : items.length ≤ 2^items.length.size :=
    (Nat.size_le.mp (Nat.le_refl items.length.size)).le
  have pay := atDepth width items.length.size items fits reachable
  have size : 2^items.length.size ≤ 2*max 1 items.length := by
    cases h : items.length.size with
    | zero =>
      have one : 1 ≤ max 1 items.length := le_max_left _ _
      simp only [Nat.pow_zero]
      omega
    | succ height =>
      have smaller : 2^height ≤ items.length := by
        by_contra! no
        have bad := Nat.size_le.mpr no
        omega
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left 2 (smaller.trans (le_max_right _ _))
  have power : 4^items.length.size = (2^items.length.size)^2 := by
    rw [← Nat.pow_mul, Nat.mul_comm items.length.size, Nat.pow_mul]
  apply pay.trans
  unfold depthBudget budget
  rw [power]
  calc
    _ ≤ 4096*(width+3)^2*(2*max 1 items.length)^2 := by gcongr
    _ = _ := by ring

end DirectedFlowCutGap.BalancedQuotaSum
