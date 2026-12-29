prelude
import Dyadic
namespace TraceBound
open LocalGraph JointCover
variable {n b m X D H N : Nat} {A : Mat n}

theorem sq_le {x y : Int} (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  by_cases e : x ≤ y
  · exact e
  have hh := Int.mul_le_mul_of_nonneg_right (show y+1 ≤ x by omega) (show 0 ≤ x by omega)
  rw [Int.add_mul,Int.one_mul] at hh
  have := Int.mul_le_mul_of_nonneg_left (show y ≤ x by omega) hy
  omega

theorem halve (s : Symm A) (r : Nat) {a : Int} (ha : 0 ≤ a)
    (h : Bound (power A (2*r)) (a*a)) : Bound (power A r) a := by
  intro u
  apply sq_le (Int.mul_nonneg ha (dot_pos u))
  rw [pairing s r]
  exact Int.le_trans (cs _ _) (Int.le_trans
    (Int.mul_le_mul_of_nonneg_right (h u) (dot_pos u)) (Int.le_of_eq (by ac_rfl)))

theorem descend (s : Symm A) (j : Nat) (H : Nat)
    (h : Bound (power A (2^j)) (↑(H^(2^j)))) : Bound A H := by
  induction j with
  | zero => simpa [one] using h
  | succ j ih =>
    apply ih
    apply halve s _ (Int.natCast_nonneg _)
    rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_two (H^_),Int.natCast_mul,Nat.mul_comm _ 2] at h
    exact h

theorem tail (s : Symm A) {j : Nat} (eq : m = 2^j)
    (h : tr (power A (2*m)) ≤ (↑(H^m) : Int)) : Bound A H := by
  subst m
  apply descend s j
  intro u
  exact Int.le_trans (frobenius s _ u) (Int.mul_le_mul_of_nonneg_right h (dot_pos _))

theorem markov (hb : 0 < b) (hd : X ≤ D) (hn : n ≤ b*D) (hx : 1+2*m ≤ X)
    {j : Nat} (eq : m = 2^j) :
    Sample.count (samples n b) (fun f => ¬Bound (centered b f) H)*H^m ≤
      (samples n b).length*n*(8*(b*b)*X*D)^m := by
  apply Nat.le_trans _ (trace_moment hb hd hn hx)
  let T := fun f : State n => tr (power (centered b f) (2*m))
  have hp : 0 ≤ Z (samples n b) T := nn (fun _ _ => positive (center_sym _ _) m)
  rw [← Int.ofNat_le, Int.natAbs_of_nonneg hp,Sample.count,← mscale,cast]
  apply monoZ
  intro f _
  by_cases he : Bound (centered b f) H
  · rw [Sample.no (by exact fun h => h he),Nat.zero_mul]
    exact positive (center_sym _ _) m
  · rw [Sample.yes he,Nat.one_mul]
    exact Int.le_of_not_gt (fun hh => he (tail (center_sym _ _) eq (Int.le_of_lt hh)))

theorem probability (hb : 0 < b) (hd : X ≤ D) (hn : n ≤ b*D) (hx : 1+2*m ≤ X)
    {j : Nat} (eq : m = 2^j) (hN : n*N^6 ≤ 2^m) (high : 2*(8*(b*b)*X*D) ≤ H) :
    Lottery.safe (samples n b) (fun f => Bound (centered b f) H) (N^6) := by
  have hp : 0 < (samples n b).length := by rw [samples,Coins.size hb];exact Nat.pow_pos hb
  refine ⟨hp,?_⟩
  have pos : 0 < 8*(b*b)*X*D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hb hb)) (by omega)) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.lt_of_lt_of_le
    (Nat.mul_pos (by decide) pos) high) : 0 < H^m)
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (markov hb hd hn hx eq))
  rw [Nat.mul_right_comm, Nat.mul_assoc _ n, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ hN)
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left high _
end TraceBound
