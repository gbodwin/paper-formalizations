import DirectedFlowCutGap.BinaryNaturalView

/-! Take a minimum over retained clipped integer coordinates using measured
bit comparisons. The initial coordinate bounds every intermediate result. -/
namespace DirectedFlowCutGap.MeasuredClippedMin

open BinaryArithmetic (lessEqual lessEqual_spec)
open BinaryNaturalView (encode encode_value encode_bits encode_paid)

private def pick (a b : Nat) : Nat × Nat :=
  let x := encode a
  let y := encode b
  let compared := lessEqual x.1 y.1
  (if compared.1 then a else b,x.2+y.2+compared.2+4)

private theorem pick_eq (a b : Nat) : (pick a b).1 = min a b := by
  have test : (lessEqual (encode a).1 (encode b).1).1 = true ↔ a ≤ b := by
    rw [(lessEqual_spec _ _).1,encode_value,encode_value]
  unfold pick
  dsimp only
  by_cases small : a ≤ b
  · rw [ite_eq_left (test.mpr small),min_eq_left small]
  · rw [ite_eq_right (fun yes => small (test.mp yes)),min_eq_right (le_of_not_ge small)]

private def pickBudget (width : Nat) : Nat :=
  32*(width+1)^2+17*(width+1)+4

private theorem pick_paid {a b width : Nat} (first : a.size ≤ width) (last : b.size ≤ width) :
    (pick a b).2 ≤ pickBudget width := by
  let x := encode a
  let y := encode b
  have widthX : x.1.length ≤ width := by simpa only [x,encode_bits,Nat.size_eq_bits_len] using first
  have widthY : y.1.length ≤ width := by simpa only [y,encode_bits,Nat.size_eq_bits_len] using last
  have left := (encode_paid a).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right first 1) 2))
  have right := (encode_paid b).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right last 1) 2))
  have compare := (lessEqual_spec x.1 y.1).2.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (max_le widthX widthY) 1))
  change x.2 ≤ _ at left
  change y.2 ≤ _ at right
  change x.2+y.2+(lessEqual x.1 y.1).2+4 ≤ _
  unfold pickBudget
  omega

def run {A : Type} (period : Nat) (coordinate : A → Nat) : List A → Nat × Nat
  | [] => (period,1)
  | a::as =>
    let tail := run period coordinate as
    let chosen := pick (coordinate a) tail.1
    (chosen.1,tail.2+chosen.2+4)

theorem run_value {A : Type} (period : Nat) (coordinate : A → Nat) (xs : List A) :
    (run period coordinate xs).1 = xs.foldr (fun a b => min (coordinate a) b) period := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [run,List.foldr_cons,pick_eq,ih]

theorem within {A : Type} (period : Nat) (coordinate : A → Nat) (xs : List A) :
    (run period coordinate xs).1 ≤ period := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [run,pick_eq]
    exact (min_le_right _ _).trans ih

def budget (width count : Nat) : Nat := count*(pickBudget width+4)+1

theorem budget_mono {width limit count total : Nat} (fits : width ≤ limit) (items : count ≤ total) :
    budget width count ≤ budget limit total := by
  unfold budget pickBudget
  gcongr

theorem run_paid {A : Type} (period : Nat) (coordinate : A → Nat) (xs : List A) {width : Nat}
    (periodFit : period.size ≤ width) (fits : ∀ a ∈ xs, (coordinate a).size ≤ width) :
    (run period coordinate xs).2 ≤ budget width xs.length := by
  induction xs with
  | nil => simp [run,budget]
  | cons x xs ih =>
    have lower := ih (fun a listed => fits a (List.mem_cons_of_mem _ listed))
    have step := pick_paid (fits x List.mem_cons_self)
      ((Nat.size_le_size (within period coordinate xs)).trans periodFit)
    simp only [run,budget,List.length_cons,Nat.add_mul,Nat.one_mul] at lower ⊢
    omega

end DirectedFlowCutGap.MeasuredClippedMin
