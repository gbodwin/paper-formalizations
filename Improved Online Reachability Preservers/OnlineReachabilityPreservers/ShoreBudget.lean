import OnlineReachabilityPreservers.ShoreRuns

/-! Include positions without departures in the test. They supply a
separate legal family and use the same input width. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W q M r : ℕ} {src : Family n p}

open scoped Classical in
noncomputable def count (src : Family n p) (W q : ℕ) : ℕ :=
  ∑ i, ((src i).toFinset.filter (Short src W q i)).card

def fee (q r : ℕ) := factor 2 (2*r*(q*q))

theorem budget (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (hq : 0 < q) (paid : M ≤ r*count src (M/p) q) :
    Flat n p 6 M (fee q r) := by
  classical
  let W := M/p
  let U (i) := (src i).toFinset.filter (Short src W q i)
  let Q (i) := (U i).filter fun x => ¬ Moves src W i x
  let rows (i) := (src i).filter fun x => decide (Moves src W i x ∧ Short src W q i x)
  have part (i) : (rows i).Sublist (src i) := List.filter_sublist
  have good (i x) (h : x ∈ rows i) : Moves src W i x ∧ Short src W q i x :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have sum : mass rows + ∑ i, (Q i).card = count src W q := by
    unfold mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have same : (rows i).toFinset = (U i).filter (Moves src W i) := by
      ext x
      simp [rows,U,and_comm,and_left_comm]
    rw [← List.toFinset_card_of_nodup ((part i).nodup (ss i)),same]
    exact card_filter_add_card_filter_not ..
  by_cases many : M ≤ 2*r*∑ i, (Q i).card
  · have sub (i) : Q i ⊆ (src i).toFinset :=
      (filter_subset ..).trans (filter_subset ..)
    have flatQ := flat_of_quiet ss free one hp long cap Q sub many
      (fun i x h e => (mem_filter.mp h).2 (moves_of_cross one (List.mem_toFinset.mp (sub i h)) e))
    apply flatQ.weaken
    unfold fee factor
    have h : 2*r ≤ 2*r*(q*q)*3^2*16 := by
      exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos hq hq)).trans
        ((Nat.le_mul_of_pos_right _ (by decide : 0 < 3^2)).trans (Nat.le_mul_of_pos_right _ (by decide)))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
  have enough : M ≤ 2*r*mass rows := by
    change M ≤ r*count src W q at paid
    rw [← sum,Nat.mul_add] at paid
    rw [mul_assoc] at many ⊢
    omega
  obtain ⟨out,sub,low,ok⟩ := short_cover ss hq part good
  have share := enough.trans (Nat.mul_le_mul_left _ low)
  rw [← mul_assoc] at share
  apply Shore.flat ss free one hp long cap (fun i => (sub i).trans (part i)) share _ ok
  · intro i x _
    exact (card_insert_le ..).trans (by simp)
  exact fun i x h => fits ss (good i x ((sub i).subset h)).1

end OnlineReachabilityPreservers.Shore
