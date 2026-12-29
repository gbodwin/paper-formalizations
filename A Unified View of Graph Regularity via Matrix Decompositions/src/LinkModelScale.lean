import LinkModelCost
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Model

def digitsBound (s L q : ℕ) := 2 + 4*s*L*q
def exponent (s L q : ℕ) := Nat.clog 2 (digitsBound s L q * (2*s+1)) * (2*s+1)
theorem Params.nn (p : Params) : 0 ≤ (p.K:ℝ) := by unfold K;positivity
theorem gridBound (p : Params) {s L q : ℕ} (hr : r ≤ s) (hk : (p.K:ℝ) ≤ L)
    (hq : 1/(p.eps:ℝ) ≤ q) (n : ℕ) :
    Dynamic.grid r n p.K p.eps + 1 ≤ digitsBound s L q * (Nat.clog 2 n + 1) := by
  let h := Nat.clog 2 n
  have a : 4*(r:ℝ)*h*p.K/p.eps ≤ ↑(4*s*L*q*h) := by
    push_cast
    calc
      _ = 4*(r:ℝ)*p.K*(1/p.eps)*h := by ring
      _ ≤ _ := by
        have := p.nn
        have := p.epsPos
        gcongr
  have b := Nat.ceil_le.mpr a
  unfold Dynamic.grid digitsBound
  change 1+⌈4*(r:ℝ)*h*p.K/p.eps⌉₊+1 ≤ _*(h+1)
  rw [Nat.mul_add _ _ 1,Nat.mul_one,Nat.add_mul]
  omega
theorem powerBound (s L q : ℕ) :
    (digitsBound s L q * (2*s+1))^(2*s+1) ≤ 2^exponent s L q := by
  rw [exponent,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
theorem productBound {s L q : ℕ} (hr : r ≤ s) (n : ℕ) :
    (digitsBound s L q * (Nat.clog 2 n + 1))^(2*r) ≤ 2^exponent s L q * (2*(n+1)) := by
  have u := Learn.growth (show 0 < 2*s+1 by omega) (digitsBound s L q) (Nat.clog 2 n)
  have t : 0 < digitsBound s L q := by unfold digitsBound;omega
  exact (Nat.pow_le_pow_right (by positivity) (by omega : 2*r ≤ 2*s+1)).trans
    (u.trans (Nat.mul_le_mul (powerBound s L q) (Learn.clog_bound n)))
theorem scaleBound {s L q D : ℕ} (hr : r ≤ s)
    (hu : D+1 ≤ digitsBound s L q * (Nat.clog 2 n+1)) :
    D ≤ 2^exponent s L q * (n+1) ∧ Join.cap n D r ≤ 2^exponent s L q * (2*(n+1)^2) := by
  have a := powerBound s L q
  have l : digitsBound s L q ≤ 2^exponent s L q :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans a)
  have h : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=n)).le
  refine ⟨(Nat.le_succ D).trans (hu.trans (Nat.mul_le_mul l (Nat.add_le_add_right h _))),?_⟩
  have t := (Nat.pow_le_pow_left hu (2*r)).trans (productBound hr n)
  exact (Nat.mul_le_mul_left _ t).trans_eq (by ring)
end Model
end GraphRegularity.Gate.Trial.Handoff
