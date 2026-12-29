prelude
import Variance38

namespace Isolate38
open LocalGraph JointCover Fabric Sample Coins
variable {n b K W a T : Nat}

theorem arithmetic {M m d g z : Nat}
    (hb : 1 < b) (hm : 0 < m) (h1 : g*(m*m)+M*(m*m) ≤ z)
    (h2 : z*(b-1) ≤ M*m*d*(b-1)+M*(m*m)*b)
    (hk : K ≤ b-1) (hd : d*K ≤ m) : g*K ≤ 2*M := by
  have p : 0 < m*m*(b-1) := Nat.mul_pos (Nat.mul_pos hm hm) (by omega)
  have h := Nat.le_trans (Nat.mul_le_mul_right _ h1) h2
  rw [Nat.add_mul,show M*(m*m)*b = M*(m*m)*(b-1)+M*(m*m) by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))]] at h
  have step : g*(m*m)*(b-1) ≤ M*m*d*(b-1) + M*(m*m) := by omega
  apply Nat.le_of_mul_le_mul_right _ p
  calc
    _ = g*(m*m)*(b-1)*K := by ac_rfl
    _ ≤ (M*m*d*(b-1)+M*(m*m))*K := Nat.mul_le_mul_right _ step
    _ = M*m*(d*K)*(b-1)+M*(m*m)*K := by rw [Nat.add_mul];ac_rfl
    _ ≤ M*m*m*(b-1)+M*(m*m)*(b-1) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)) (Nat.mul_le_mul_left _ hk)
    _ = _ := by rw [Nat.two_mul,Nat.add_mul];ac_rfl

def Covered (f : State n) := ∀ x, 0 < load id (graph f) x

theorem bound (hb : 1 < b) (hn : 0 < n) (hk : K ≤ b-1)
    (hd : b^(n-1)*K ≤ n*(b-1)^(n-1)) :
    count (samples n b) Covered * K ≤ 2*(samples n b).length := by
  have hp : 0 < b := by omega
  apply arithmetic hb (Nat.mul_pos hn (Nat.pow_pos (by omega))) _ (second hp) hk hd
  apply quadratic (mean hp)
  intro f h
  have hz : isolated f = 0 := by
    unfold isolated
    rw [Host.list_congr (g := fun _ => 0) (fun x _ => by
      exact Sample.no (fun hm => Nat.ne_of_gt (h x) ((degreeZero f x).mp hm))),mconst,Nat.mul_zero]
  rw [hz,Nat.zero_mul]

theorem bernoulli (b i : Nat) : b^i*(b-i) ≤ (b-1)^i*b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm _ (b-1),Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (b-1) ih)
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    by_cases h : i+1 ≤ b
    · have ht : b-(i+1)+1=b-i := by omega
      have hm := congrArg (fun j => b*j) ht
      simp only [Nat.mul_add,Nat.mul_one] at hm
      rw [Nat.mul_sub _ b 1,Nat.mul_one,Nat.mul_comm (b-i) b]
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : b ≤ i+1),Nat.mul_zero];omega

theorem block {i : Nat} (hi : 0 < i) (he : b = 2*i) :
    b^b ≤ (b-1)^b * 4 := by
  have h : b^i ≤ (b-1)^i*2 := by
    apply Nat.le_of_mul_le_mul_right _ hi
    have hl := bernoulli b i
    rw [show b-i=i by omega] at hl
    rw [Nat.mul_assoc,← he]; exact hl
  rw [show b^b=(b^i)^2 by rw [← Nat.pow_mul,Nat.mul_comm i,← he],
    show (b-1)^b=((b-1)^i)^2 by rw [← Nat.pow_mul,Nat.mul_comm i,← he],
    show 4=2^2 by decide,← Nat.mul_pow]
  exact Nat.pow_le_pow_left h _

theorem late {k : Nat} (hk : 0 < k) (hb : b=2^(3*k)) (hn : n=k*b) :
    count (PairLaw.ER n 1 b) Covered * 2^k ≤ 2*(PairLaw.ER n 1 b).length := by
  have he : b = 2*2^(3*k-1) := by rw [← Nat.pow_succ',show (3*k-1).succ=3*k by omega,hb]
  have ht : 2^k < b := by rw [hb];exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  have ep : 0 < b := by omega
  have en : 0 < n := hn.symm ▸ Nat.mul_pos hk ep
  have eq : PairLaw.ER n 1 b = samples n b := rfl
  rw [eq]
  apply bound (by omega) en (by omega)
  have ratio : b^(n-1) ≤ (b-1)^(n-1)*4^k := by
    have h := Nat.pow_le_pow_left (block (Nat.pow_pos (by decide)) he) k
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm b k,← hn] at h
    apply Nat.le_of_mul_le_mul_right _ ep
    rw [Nat.mul_right_comm _ (4^k)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le b 1)))
    rw [← Nat.pow_succ,← Nat.pow_succ,show (n-1).succ=n by omega]
    exact h
  apply Nat.le_trans (Nat.mul_le_mul_right _ ratio)
  rw [Nat.mul_assoc,← Nat.mul_pow,show 4*2=2^3 by decide,← Nat.pow_mul,← hb,Nat.mul_comm n]
  exact Nat.mul_le_mul_left _ (hn.symm ▸ Nat.le_mul_of_pos_left _ hk)

theorem readyFailure {k : Nat} (hk : 0 < k) (hb : b=2^(3*k)) (hn : n=k*b) :
    count (PairLaw.ER n 1 b) (Event38.Ready W a T) * 2^k ≤ 2*(PairLaw.ER n 1 b).length := by
  apply Nat.le_trans _ (late hk hb hn)
  apply Nat.mul_le_mul_right
  apply mono
  intro f _
  by_cases h : Event38.Ready W a T f
  · have hc : Covered f := fun x => Nat.lt_of_lt_of_le h.pos (h.low x)
    simp [h,hc]
  · simp [h]
end Isolate38
