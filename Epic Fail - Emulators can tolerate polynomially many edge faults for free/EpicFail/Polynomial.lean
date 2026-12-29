import EpicFail.GeneralOdd
namespace EpicFail.Odd

def polyRoot (h : ℕ) := (16*(24+60*(2*h)*(h+1)^2))*(24*(20*(h+1)))

def polyFactor (h : ℕ) := 240*(h+1)+432*polyRoot h

theorem root_pos (h : ℕ) : 0 < polyRoot h := by unfold polyRoot; positivity

theorem root_bound (h : ℕ) : 16*meetFactor h ≤ (polyRoot h)^(2*h+1) := by
  let s := 20*(h+1)
  have hs : 0 < s := by unfold s; positivity
  let Z := s^(2*h)*24^(2*h)
  have hz : 1 ≤ Z := Nat.mul_pos (pow_pos hs _) (by positivity)
  have eq : unitCost h 4 = (h+1)*s^h := by
    unfold unitCost s
    rw [show (4+1)*((2*h+1+1)*2) = 20*(h+1) by ring]
  have one : (unitCost h 4)^2*24^(2*h-2) ≤ (h+1)^2*Z := by
    rw [eq,mul_pow,← pow_mul,Nat.mul_comm h 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have two : unitCost h 4*24^(2*h-1) ≤ (h+1)^2*Z := by
    rw [eq,mul_assoc]
    exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.mul_le_mul (Nat.pow_le_pow_right hs (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)))
  have maj : meetFactor h ≤ (24+60*(2*h)*(h+1)^2)*Z := by
    unfold meetFactor
    rw [mul_assoc (20*_),(mul_assoc (40*_))]
    refine (Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right 24 hz)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 20 (show 2*h-1 ≤ 2*h by omega)) one))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 40 (show 2*h-1 ≤ 2*h by omega)) two)).trans ?_
    exact le_of_eq (by ring)
  refine (Nat.mul_le_mul_left 16 maj).trans ?_
  unfold polyRoot
  rw [← mul_assoc,mul_pow]
  refine Nat.mul_le_mul (Nat.le_self_pow (by omega) _) ?_
  unfold Z
  rw [← mul_pow,mul_comm s]
  exact Nat.pow_le_pow_right (by positivity) (by omega)

variable {a z n k h q f t j b : ℕ}
theorem tight_power (ha : 0 < a) (hle : 2*h+1 ≤ a)
    (hq : q^a ≤ 16*meetFactor h*n*z) (hb : n^(a+1)*z ≤ b^a) :
    n*q ≤ polyRoot h*b := by
  have cap := (root_bound h).trans (Nat.pow_le_pow_right (root_pos _) hle)
  have le : (n*q)^a ≤ (polyRoot h*b)^a := by
    calc
      _ = n^a*q^a := by rw [mul_pow]
      _ ≤ n^a*(16*meetFactor h*n*z) := Nat.mul_le_mul_left _ hq
      _ = 16*meetFactor h*(n^(a+1)*z) := by rw [pow_succ]; ring
      _ ≤ (polyRoot h)^a*b^a := Nat.mul_le_mul cap hb
      _ = _ := by rw [mul_pow]
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h ha.ne').not_ge le

theorem tight_combine (eq : k = 2*h+1) (hn : 0 < n) (hk : 3 ≤ k)  (hq : 0 < q)
    (hj : n*q ≤ j) (lower : j*q^(k-1) ≤ 2*t) (upper : Dispersion n k h f (meetFactor h) j q t)
    (budget : Budget n f k (h+1) b) : n*q ≤ polyRoot h*b := by
  have hc := factor_pos h
  obtain ⟨base,first,second,_⟩ := budget
  have pos : 0 < j := (Nat.mul_pos hn hq).trans_le hj
  have low := (Nat.mul_le_mul_right (q^(k-1)) hj).trans lower
  rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)] at low
  rcases le_or_gt t (2*n^2) with ht|ht
  · have small : q^k ≤ (16*(meetFactor h))*n*1 := by
      apply Nat.le_of_mul_le_mul_left _ hn
      calc
        _ ≤ 2*(2*n^2) := low.trans (Nat.mul_le_mul_left _ ht)
        _ = 4*n^2 := by ring
        _ ≤ (16*(meetFactor h))*n^2 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    exact tight_power (by omega : 0 < k) (by omega) small (by simpa using base)
  let A := f^k*q^(k-3)
  let B := f^(h+1)*q^(k-2)
  have large : t^2 ≤ 2*n^2*((meetFactor h)*j*(A+B)) := by
    change t^2 ≤ n^2 * (t + (meetFactor h)*j*(A+B)) at upper
    have le := Nat.mul_le_mul_right t ht.le
    linarith only [le,upper]
  have pre : q^(2*k-1) ≤ 8*(meetFactor h)*n*(A+B) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hn pos)
    calc
      (n*j)*q^(2*k-1) = (n*q)*j*(q^(k-1))^2 := by
        rw [← pow_mul, show 2*k-1 = (k-1)*2+1 by omega,pow_succ]; ring
      _ ≤ j*j*(q^(k-1))^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj)
      _ = (j*q^(k-1))^2 := by ring
      _ ≤ (2*t)^2 := Nat.pow_le_pow_left lower 2
      _ = 4*t^2 := by ring
      _ ≤ 4*(2*n^2*((meetFactor h)*j*(A+B))) := Nat.mul_le_mul_left _ large
      _ = _ := by ring
  rcases le_total B A with h1|h2
  · have bound : q^(k+2) ≤ 16*(meetFactor h)*n*f^k := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (k-3))
      rw [← pow_add, show k+2+(k-3) = 2*k-1 by omega]
      exact pre.trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 A)).trans
        (by unfold A; apply le_of_eq; ring))
    exact tight_power (by omega : 0 < k+2) (by omega) bound first
  · have bound : q^(k+1) ≤ 16*(meetFactor h)*n*f^(h+1) := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (k-2))
      rw [← pow_add, show k+1+(k-2) = 2*k-1 by omega]
      exact pre.trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 B)).trans
        (by unfold B; apply le_of_eq; ring))
    exact tight_power (by omega : 0 < k+1) (by omega) bound second


end EpicFail.Odd
