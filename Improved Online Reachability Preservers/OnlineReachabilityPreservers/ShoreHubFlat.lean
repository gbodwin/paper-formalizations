import OnlineReachabilityPreservers.ShoreSpacing

/-! The selection uses the original marking to measure chain length,
even when a whole auxiliary path will be removed later. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings LastArc Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M g q b r : ℕ} {src rows out : Family n p}

theorem hub_flat (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (part : ∀ i, (rows i).Sublist (src i)) (sub : ∀ i, (out i).Sublist (rows i))
    (share : M ≤ r*mass out) (go : ∀ i, ∀ x ∈ out i, Moves src (M/p) i x)
    (pb : 0 < b) (pq : 0 < q) (labels : BinLabels src rows (M/p) g b)
    (miss : ∀ i, ∀ x ∈ out i, ¬ Hub src rows (M/p) g q i x) :
    Flat n p 6 M (Crest.fee (r*(96*b*q)*16)) := by
  let W := M/p
  obtain ⟨mid,cut,low,good⟩ := spaced_class (fun i => (part i).nodup (ss i)) sub pb pq labels miss
  have incl i := ((cut i).trans (sub i)).trans (part i)
  obtain ⟨kept,select,keep,back⟩ := reserve_both (src:=src) (W:=W)
    (fun i => (incl i).nodup (ss i))
    (fun i x => (left src W i x).val) (fun i x => (right src W i x).val)
    (fun i x h => fits ss (go i x ((cut i).subset h)))
  have full i := (select i).trans (incl i)
  have base : Support src kept 6 := by
    refine ⟨fun i _ _ h => listBefore_of_sublist (ss i) (full i) h,?_,free⟩
    intro i j x y ne a c d e
    exact one ne ((full i).subset a) ((full j).subset c) ((full i).subset d) ((full j).subset e)
  have safe := barrier_of_tight ss base one incl select
    (fun i x h => go i x (((select i).trans (cut i)).subset h)) back
    (fun i x a y c => (good i x ((select i).subset a) y ((select i).subset c)).1)
    (fun i x a y c => (good i x ((select i).subset a) y ((select i).subset c)).2)
  apply Crest.trim ss hp long cap (fun i => (kept i).toFinset)
    (fun i _ m => List.mem_toFinset.mpr ((full i).subset (List.mem_toFinset.mp m))) _
    (safe.legal ss base full)
  simp only [List.toFinset_card_of_nodup ((full _).nodup (ss _))]
  rw [mul_assoc,mul_assoc]
  exact share.trans (Nat.mul_le_mul_left _ (low.trans (Nat.mul_le_mul_left _ keep)))

open scoped Classical in
noncomputable def exceptions (src rows : Family n p) (W g q : ℕ) :=
  ∑ i, ((rows i).toFinset.filter fun x => ¬ Hub src rows W g q i x).card

def hubCost (b q r : ℕ) := 2*r*(96*b*q)*16

theorem exceptions_flat (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (part : ∀ i, (rows i).Sublist (src i)) (labels : BinLabels src rows (M/p) g b)
    (pb : 0 < b) (pq : 0 < q) (many : M ≤ r*exceptions src rows (M/p) g q) :
    Flat n p 6 M (Crest.fee (hubCost b q r)) := by
  classical
  let W := M/p
  let U (i) := (rows i).toFinset.filter fun x => ¬ Hub src rows W g q i x
  let Q (i) := (U i).filter fun x => ¬ Moves src W i x
  let moving (i) := (rows i).filter fun x => decide
    (Moves src W i x ∧ ¬ Hub src rows W g q i x)
  have sub (i) : (moving i).Sublist (rows i) := List.filter_sublist
  have good (i x) (h : x ∈ moving i) : Moves src W i x ∧ ¬ Hub src rows W g q i x :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have sum : mass moving + ∑ i, (Q i).card = exceptions src rows W g q := by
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
    have size : 2*r ≤ hubCost b q r :=
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 96) pb) pq)).trans
        (Nat.le_mul_of_pos_right _ (by decide : 0 < 16))
    exact Crest.trim ss hp long cap Q incl (plenty.trans (Nat.mul_le_mul_right _ size))
      (HalfCrossing.split ss one free (by decide) quiet)
  have share : M ≤ 2*r*mass moving := by
    change M ≤ r*exceptions src rows W g q at many
    rw [← sum,Nat.mul_add] at many
    rw [mul_assoc] at plenty ⊢
    omega
  exact hub_flat ss free one hp long cap part sub share (fun i x h => (good i x h).1)
    pb pq labels (fun i x h => (good i x h).2)

end OnlineReachabilityPreservers.Shore
