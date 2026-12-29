import Spanning.LevelEvents

namespace Spanning.Levels
open Finset
variable {n k B A d j Z : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def events (n k : ℕ) := 1 + k*n + (k+1)*n + (k+1)*n*n

theorem failure_bound (b : Bias K) (I : Input n) (bp : 0 < B)
    (enough : 2 ≤ d*b.p) (large : d*(B+j) ≤ A)
    (rate : n*b.p^k ≤ Z) (final : 4*Z+j ≤ A) :
    (random b I k B j).prob (failures I A B) ≤ (events n k : K)/(2:K)^j := by
  let μ := random b I k B j
  have h : μ.prob (fun a => A < (survivors (plan I a) k).card) ≤ 1/(2:K)^j :=
    le_trans (μ.prob_mono (fun _ e => final.trans_lt e)) (last_tail b I rate B j)
  unfold failures
  apply (μ.either _ _).trans
  apply le_trans (add_le_add h ((μ.either _ _).trans
    (add_le_add (all_marks b I enough large) ((μ.either _ _).trans
      (add_le_add (all_pools b I bp) (all_groups b I bp))))))
  unfold events
  push_cast
  exact le_of_eq (by ring)

def result (I : Input n) (A B : ℕ) (a : Tape n k) :=
  let p := plan I a
  let H := I.graph.filter fun e => lookup p e
  Spanner I.graph H (2*(k+1)-1) ∧ H.card ≤ n*(k+1+A*B)

theorem size_bound (b : Bias K) (I : Input n) (bp : 0 < B)
    (enough : 2 ≤ d*b.p) (large : d*(B+j) ≤ A)
    (rate : n*b.p^k ≤ Z) (final : 4*Z+j ≤ A) :
    (random b I k B j).prob (fun a => ¬result I A B a) ≤ (events n k : K)/(2:K)^j := by
  apply le_trans _ (failure_bound b I bp enough large rate final)
  apply Law.prob_mono
  intro a bad
  exact by_contradiction fun good => bad (conditional_size (regular_of_clean I a good) bp)

theorem event_count (hn : 2 ≤ n) (le : k+1 ≤ n) : events n k ≤ n^5 := by
  have i : 1 ≤ n := by omega
  have j : 1 ≤ n^3 := Nat.one_le_pow _ _ i
  have a : n*n ≤ n^3 := by rw [← sq]; exact Nat.pow_le_pow_right i (by decide)
  have b := (Nat.mul_le_mul_right n (show k ≤ n by omega)).trans a
  have c := (Nat.mul_le_mul_right n le).trans a
  have d : (k+1)*n*n ≤ n^3 := by
    rw [pow_succ n 2,sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)
  have e : 4*n^3 ≤ n^5 := by
    rw [show n^5 = n^2*n^3 by ring]
    exact Nat.mul_le_mul_right _ (show 2^2 ≤ n^2 from Nat.pow_le_pow_left hn 2)
  unfold events
  omega

theorem round_error (hn : 2 ≤ n) (le : k+1 ≤ n) :
    (events n k : K)/(2:K)^(Nat.clog 2 n*100) ≤ 1/(n:K)^95 := by
  have p : (0:K) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have e : events n k * n^95 ≤ 2^(Nat.clog 2 n*100) := by
    rw [pow_mul]
    apply (Nat.mul_le_mul_right _ (event_count hn le)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  exact_mod_cast e

end Spanning.Levels
