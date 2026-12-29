import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Review89.Weighted

/-! Proposed replacement, not an assumption of the paper. Weighted
preprocessing can query individual edge weights anywhere. Postprocessing
is free and may use the fixed topology but has no fresh weight access.
For each seed the complete decoded edge set is therefore a terminal value. -/
namespace Spanning.Review89.Weighted
open Finset
variable {n p M s k : ℕ} {Hvy : Net n}

/-- No cap on the amount of computation between weight probes.
An arbitrary ordered pair may be probed, in either orientation. -/
inductive Reader (n : ℕ) : ℕ → Type
| done {p : ℕ} (H : Net n) : Reader n p
| ask {p : ℕ} (x y : Vertex n) (f : ℕ → Reader n p) : Reader n (p+1)

def Reader.run (c : Cost n) : {p : ℕ} → Reader n p → Net n
| _, .done H => H
| _, .ask x y f => (f (c (key x y))).run c

def Reader.seen (c : Cost n) : {p : ℕ} → Reader n p → Net n
| _, .done _ => ∅
| _, .ask x y f => insert (key x y) ((f (c (key x y))).seen c)

theorem Reader.size (P : Reader n p) (c : Cost n) : (P.seen c).card ≤ p := by
  induction P with
  | done => simp [seen]
  | ask x y _ ih =>
    rw [seen]
    exact (card_insert_le ..).trans (Nat.succ_le_succ (ih _))

theorem unchanged (P : Reader n p) (e : Pair n) (miss : e ∉ P.seen (baseline Hvy M)) :
    P.run (rare Hvy M e) = P.run (baseline Hvy M) := by
  induction P with
  | done => rfl
  | ask x y f ih =>
    rw [Reader.seen,mem_insert,not_or] at miss
    have eq : rare Hvy M e (key x y) = baseline Hvy M (key x y) :=
      ite_eq_right (Ne.symm miss.1)
    rw [Reader.run,Reader.run,eq]
    exact ih _ miss.2

def Wins (P : Reader n p) (s k : ℕ) (c : Cost n) :=
  (P.run c).card ≤ s ∧ Stretches (full n) (P.run c) c k

open Classical in
noncomputable def small (S : Net n) (s : ℕ) := if S.card ≤ s then S else ∅

open Classical in
theorem one_seed (P : Reader n p) (Hvy : Net n) (gap : k < M) (s : ℕ) :
    (((full n \ Hvy).filter fun e => Wins P s k (rare Hvy M e))).card ≤
      (P.seen (baseline Hvy M)).card + s := by
  classical
  let base := baseline Hvy M
  have sub : ((full n \ Hvy).filter fun e => Wins P s k (rare Hvy M e)) ⊆
      P.seen base ∪ small (P.run base) s := by
    intro e m
    obtain ⟨he,cap,win⟩ := mem_filter.mp m
    by_cases q : e ∈ P.seen base
    · exact mem_union_left _ q
    have a := necessary gap (mem_sdiff.mp he).1 win
    rw [unchanged P e q] at a cap
    exact mem_union_right _ (by rw [small,ite_eq_left cap];exact a)
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  unfold small
  split
  · assumption
  · simp

open Classical in
noncomputable def winners {S : Type} (coins : Finset S) (P : S → Reader n p)
    (s k : ℕ) (c : Cost n) := coins.filter fun i => Wins (P i) s k c

/-- For each weighted input with one heavy edge per vertex assume
at least a/b success, sparsity and stretch jointly. Even on a single
fixed heavy matching, the expected number of distinct weight probes on
the baseline plus s must be at least a/b times the nonmatching edges. -/
theorem lower {S : Type} (coins : Finset S) (P : S → Reader n p)
    (matchH : Matching Hvy) (big : 2 ≤ M) (gap : k < M) {a b : ℕ}
    (ok : ∀ c : Cost n, OneHeavy c M →
      a * coins.card ≤ b * (winners coins P s k c).card) :
    (full n \ Hvy).card * (a * coins.card) ≤
      b * ((∑ i ∈ coins, ((P i).seen (baseline Hvy M)).card) + coins.card*s) := by
  classical
  let T := full n \ Hvy
  let X := fun e i => if Wins (P i) s k (rare Hvy M e) then (1:ℕ) else 0
  have row (e) (m : e ∈ T) : a*coins.card ≤ b * ∑ i ∈ coins, X e i := by
    simpa [X,winners] using ok _ (promise matchH big (mem_sdiff.mp m).2).1
  have col (i) (_ : i ∈ coins) :
      ∑ e ∈ T, X e i ≤ ((P i).seen (baseline Hvy M)).card + s := by
    simpa [X,T] using one_seed (P i) Hvy gap s
  have t := sum_le_sum row
  have r := sum_le_sum col
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at t
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at r
  exact t.trans (Nat.mul_le_mul_left b r)

theorem worst_case {S : Type} (coins : Finset S) (live : coins.Nonempty)
    (P : S → Reader n p) (matchH : Matching Hvy) (big : 2 ≤ M) (gap : k < M)
    {a b : ℕ} (ok : ∀ c : Cost n, OneHeavy c M →
      a * coins.card ≤ b * (winners coins P s k c).card) :
    a * (full n \ Hvy).card ≤ b * (p+s) := by
  have r := sum_le_sum (s:=coins) (fun i _ => (P i).size (baseline Hvy M))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at r
  have t := (lower coins P matchH big gap ok).trans
    (Nat.mul_le_mul_left b (Nat.add_le_add r (le_refl _)))
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr live)
  calc
    _ = (full n \ Hvy).card * (a*coins.card) := by ring
    _ ≤ _ := t
    _ = _ := by ring

end Spanning.Review89.Weighted
