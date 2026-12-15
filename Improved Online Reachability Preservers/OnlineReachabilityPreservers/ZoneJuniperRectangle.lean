import OnlineReachabilityPreservers.FrozenCappedRectanglePositiveMargin
import OnlineReachabilityPreservers.SharedBinsQuota
import OnlineReachabilityPreservers.TenMeanCleaning

/-! Test a capped family on a rectangle at the original averages. Only the retained vertices enter the charge. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.HundredMean
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
  {rows : Fin p → List V} {A : Finset V}

def Result (n p k M : ℕ) :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
    (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) k ∧ M ≤ 8*∑ i, (out i).length ∧
      (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out

def marks (rows : Fin p → List V) (A : Finset V) (i : Fin p) :=
  (rows i).toFinset ∩ A

structure Frame (rows : Fin p → List V) (A : Finset V) (n M k : ℕ) : Prop where
  simple : ∀ i, (rows i).Nodup
  free : BridgeFree (Before rows) k
  upper : (∑ i, (rows i).length) ≤ M
  degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4*M/n
  fit : A.card ≤ n
  dense : 8*n ≤ M
  long : 8*p ≤ M
  hn : 0 < n
  hp : 0 < p

theorem Frame.fee (h : Frame rows A n M k) (fail : ¬Result n p k M)
    (C : Finset V) (B : Finset (Fin p)) (sub : C ⊆ A)
    (Y : Fin p → Finset V) (part : ∀ i, Y i ⊆ marks rows C i)
    (width : ∀ i, (Y i).card ≤ 4*M/p) :
    4*n*p*(∑ i ∈ B, (Y i).card) ≤ p*M*C.card + n*M*B.card := by
  let kept (i) := (rows i).filter fun v => decide (v ∈ Y i)
  have ss (i) : (kept i).Sublist (rows i) := List.filter_sublist
  have simple (i) := (ss i).nodup (h.simple i)
  have eq (i) : (kept i).toFinset = Y i := by
    ext v
    simp only [List.mem_toFinset,kept,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨List.mem_toFinset.mp (mem_inter.mp (part i m)).1,m⟩⟩
  have degree (v) : (occurrences (fun i => (kept i).toFinset) v).card ≤ 4*M/n := by
    refine (card_le_card ?_).trans (h.degree v)
    intro i m
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((ss i).subset
      (List.mem_toFinset.mp ((mem_filter.mp m).2))))
  by_contra! big
  apply fail
  refine regularization_list_frozen_of_positive_capped_rectangle (half:=false) kept simple
    (localOrderAdmissible_of_sublist (half:=false) h.simple ss h.free) h.hn h.hp
    (by have := h.dense; omega) (by have := h.long; omega) ?_ degree
    ((sum_le_sum fun i _ => (ss i).length_le).trans h.upper) C B
    ((card_le_card sub).trans h.fit) ((card_le_univ _).trans_eq (Fintype.card_fin p)) ?_
  · intro i
    rw [← List.toFinset_card_of_nodup (simple i),eq]; exact width i
  have same (i) : (kept i).toFinset ∩ C = Y i := by
    rw [eq,inter_eq_left.mpr ((part i).trans inter_subset_right)]
  simp_rw [same]
  have real : (p:ℝ)*M*C.card + (n:ℝ)*M*B.card <
      4*(n:ℝ)*p*(↑(∑ i ∈ B, (Y i).card : ℕ):ℝ) := by exact_mod_cast big
  have hn := h.hn
  have hp := h.hp
  field_simp
  linarith

end OnlineReachabilityPreservers.HundredMean
