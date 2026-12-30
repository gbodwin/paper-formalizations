import OnlineReachabilityPreservers.AssignmentControlPhase
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

open Finset

def budget (G Q : List (Arc n)) (p : ℕ) := certifiedBudget (rule G) Q.toFinset p G.length

theorem threshold (G Q : List (Arc n)) (p : ℕ) :
    let b := budget G Q p
    b ≤ G.length ∧ (KnownBudgetCertified (rule G) Q.toFinset p b ∨ b = G.length) ∧
    ∀ f < b, ¬ KnownBudgetCertified (rule G) Q.toFinset p f := by
  let S := (range (G.length+1)).filter (KnownBudgetCertified (rule G) Q.toFinset p)
  unfold budget certifiedBudget
  change (least? S).getD G.length ≤ G.length ∧ (KnownBudgetCertified (rule G) Q.toFinset p ((least? S).getD G.length) ∨ (least? S).getD G.length = G.length) ∧ ∀ f < (least? S).getD G.length, ¬ KnownBudgetCertified (rule G) Q.toFinset p f
  cases eq : least? S with
  | none =>
    refine ⟨le_rfl,Or.inr rfl,fun f h ok => ?_⟩
    have mem : f ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt h),ok⟩
    rw [least?_eq_none.mp eq] at mem
    exact notMem_empty _ mem
  | some b =>
    obtain ⟨small,good⟩ := mem_filter.mp (least?_mem eq)
    have cap := Nat.le_of_lt_succ (mem_range.mp small)
    refine ⟨cap,Or.inl good,fun f h ok => ?_⟩
    exact (Nat.not_le_of_lt h) (least?_le eq
      (mem_filter.mpr ⟨mem_range.mpr (lt_trans h (mem_range.mp small)),ok⟩))

def loop {x p : ℕ} {G Q : List (Arc n)} (hn : n ≤ x) (m : G.length ≤ x)
    (hp : p ≤ x) (o : Ordered Q) (d : Arc n) (k f : ℕ)
    (cap : f+k = G.length) (before : f ≤ budget G Q p) :
    let b := budget G Q p
    Search (graphWord G) (units p) (pair d) (rows Q) (units (2*k)) (units (2*f)) (units (2*b))
      (pathWord (knownBudgetPath (rule G) Q.toFinset p b d)) ((k+1)*attemptBound.eval x) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨le,_⟩ := threshold G Q p
    have eq : f = budget G Q p := le_antisymm before (by omega)
    subst f
    have run := attempt (F := budget G Q p) ⟨hn,m,hp,le.trans m⟩ o d
    exact .stop run.run (.inr rfl) (by simpa using run.paid)
  | succ k ih =>
    have run := attempt (x := x) (G := G) (p := p) (F := f) ⟨hn,m,hp,by omega⟩ o d
    obtain ⟨_,success,firstGood⟩ := threshold G Q p
    by_cases eq : f = budget G Q p
    · subst f
      refine .stop run.run (.inl (run.verdict.mpr (success.resolve_right (by omega)))) ?_
      exact run.paid.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · have strict := lt_of_le_of_ne before eq
      have tail := ih (f+1) (by omega) strict
      rw [Nat.mul_succ 2 f] at tail
      rw [Nat.mul_succ 2 k]
      refine .again run.run (fun hit => firstGood _ strict (run.verdict.mp hit)) tail ?_
      rw [Nat.succ_mul (k+1),Nat.add_comm]
      exact Nat.add_le_add_left run.paid _

theorem allOrdered (n : ℕ) : Ordered (steinerAllArcQueries n) := by
  let D := steinerAllArcQueries n
  have eq : steinerPresentArcQueries D.toFinset = D := by
    unfold steinerPresentArcQueries
    exact List.filter_eq_self.mpr fun a ha => decide_eq_true (List.mem_toFinset.mpr ha)
  change Ordered D
  rw [← eq,OfflineController.order_eq,Ordered,OfflineController.order,List.pairwise_map]
  exact (Finset.sortedLT_sort _).pairwise

theorem allSet (n : ℕ) : (steinerAllArcQueries n).toFinset = univ := by
  ext e
  simp [steinerAllArcQueries_cover]

def searchBound := (X+C 1)*attemptBound
def price (G : List (Arc n)) (p : ℕ) := certifiedBudget (rule G) univ p G.toFinset.card
def answer (G : List (Arc n)) (p : ℕ) (d : Arc n) := knownBudgetPath (rule G) univ p (price G p) d

def searchRun {x p : ℕ} {G : List (Arc n)} (hn : n ≤ x) (m : G.length ≤ x) (hp : p ≤ x)
    (unique : G.Nodup) (d : Arc n) :
    Search (graphWord G) (units p) (pair d) (rows (steinerAllArcQueries n))
      (units (fields (rows G))) [] (units (2*price G p)) (pathWord (answer G p d))
      ((G.length+1)*attemptBound.eval x) := by
  have run := loop hn m hp (allOrdered n) d G.length 0 (by omega) (Nat.zero_le _)
  dsimp only [budget] at run
  unfold answer price
  rw [fields_rows,List.toFinset_card_of_nodup unique]
  rw [allSet] at run
  exact run

end
end OnlineReachabilityPreservers.AssignmentController
