import OnlineReachabilityPreservers.ShoreChains
import OnlineReachabilityPreservers.CrestCleaning

/-! If almost all marked positions must sit inside long chains,
the statement is uniform over markings, score choices and linear
restrictions. Quiet positions need no colors. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M g q r : ℕ} {src rows : Family n p} {f : Score n p}

open scoped Classical in
noncomputable def outside (src rows : Family n p) (W g q : ℕ) (f : Score n p) :=
  ∑ i, ((rows i).toFinset.filter fun x => ¬ Center src rows W g q f i x).card

def rate (g q r : ℕ) := cost (g*(2*q)) (2*r)

theorem outside_flat (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (part : ∀ i, (rows i).Sublist (src i)) (score : Between src (M/p) f)
    (pg : 0 < g) (pq : 0 < q) (many : M ≤ r*outside src rows (M/p) g q f) :
    Flat n p 6 M (Crest.fee (rate g q r)) := by
  classical
  let W := M/p
  let U (i) := (rows i).toFinset.filter fun x => ¬ Center src rows W g q f i x
  let Q (i) := (U i).filter fun x => ¬ Moves src W i x
  let moving (i) := (rows i).filter fun x => decide
    (Moves src W i x ∧ ¬ Center src rows W g q f i x)
  have sub (i) : (moving i).Sublist (rows i) := List.filter_sublist
  have good (i x) (h : x ∈ moving i) : Moves src W i x ∧ ¬ Center src rows W g q f i x :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have sum : mass moving + ∑ i, (Q i).card = outside src rows W g q f := by
    unfold mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have same : (moving i).toFinset = (U i).filter (Moves src W i) := by
      ext x
      simp only [moving,U,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_filter]
      tauto
    rw [← List.toFinset_card_of_nodup (((sub i).trans (part i)).nodup (ss i)),same]
    exact card_filter_add_card_filter_not ..
  by_cases plenty : M ≤ 2*r*∑ i, (Q i).card
  · have incl (i) : Q i ⊆ (src i).toFinset := by
      intro x h
      exact List.mem_toFinset.mpr ((part i).subset
        (List.mem_toFinset.mp (mem_filter.mp (mem_filter.mp h).1).1))
    have quiet : ∀ i x, x ∈ Q i → ¬ Cross src W i x 2 :=
      fun i x h e => (mem_filter.mp h).2 (moves_of_cross one (List.mem_toFinset.mp (incl i h)) e)
    have size : 2*r ≤ rate g q r :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.mul_pos pg (Nat.mul_pos (by decide) pq)))
    exact Crest.trim ss hp long cap Q incl (plenty.trans (Nat.mul_le_mul_right _ size))
      (HalfCrossing.split ss one free (by decide) quiet)
  have share : M ≤ 2*r*mass moving := by
    change M ≤ r*outside src rows W g q f at many
    rw [← sum,Nat.mul_add] at many
    rw [mul_assoc] at plenty ⊢
    omega
  have paint := paint_outside (fun i => (part i).nodup (ss i)) sub pg pq
    (fun i x h => (good i x h).2)
  exact painted_flat ss free one hp long cap (fun i => (sub i).trans (part i)) share
    (fun i x h => (good i x h).1) score (by positivity) paint

end OnlineReachabilityPreservers.Shore
