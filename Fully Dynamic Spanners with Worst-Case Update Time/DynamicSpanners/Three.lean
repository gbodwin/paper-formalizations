import DynamicSpanners.Stream
import Mathlib.Tactic.Ring

namespace DynamicSpanners.Plan

/-- Group outdegree cap, including the final ungrouped instance. -/
def Bounded (W : ℕ) : Plan → ℕ → Prop
  | base _, D => D ≤ W
  | layer s t d r, _ => s ≤ W ∧ r.Bounded W (t*d)

/-- Integer schedule. z squares on each recursive descent. -/
def three (q k z : ℕ) : ℕ → Plan
  | 0 => base k
  | l+1 =>
    if q ≤ z then base k
    else layer (2*q*k) (q/z) ((q/z)*k) (three q k (z*z) l)

theorem three_fit {D q k z l : ℕ} (zp : 0 < z) (enough : q ≤ z^(2^l))
    (cap : D*z ≤ q*q*k) :
    (three q k z l).Fits D ∧ (three q k z l).Bounded (2*q*k) D := by
  have done {z D : ℕ} (zp : 0 < z) (cap : D*z ≤ q*q*k) (e : q ≤ z) : D ≤ 2*q*k := by
    apply Nat.le_of_mul_le_mul_right _ zp
    calc
      _ ≤ q*q*k := cap
      _ ≤ z*q*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e)
      _ ≤ 2*q*k*z := by rw [show 2*q*k*z = (z*q*k) * 2 by ring]; omega
  induction l generalizing z D with
  | zero =>
    simp only [Nat.pow_zero, Nat.pow_one] at enough
    exact ⟨trivial,done zp cap enough⟩
  | succ l ih =>
    rw [three]
    split
    next e => exact ⟨trivial,done zp cap e⟩
    next e =>
      let t := q/z
      have tz : t*z ≤ q := Nat.div_mul_le_self ..
      have tpos : 1 ≤ t := (Nat.le_div_iff_mul_le zp).mpr (by omega)
      have qle : q ≤ (2*t)*z := by
        apply (Nat.lt_mul_div_succ q zp).le.trans
        rw [Nat.mul_comm z]
        exact Nat.mul_le_mul_right _ (by change t+1 ≤ _; omega)
      have room : D ≤ t*(2*q*k) := by
        apply Nat.le_of_mul_le_mul_right _ zp
        exact cap.trans ((Nat.mul_le_mul_right k (Nat.mul_le_mul_right q qle)).trans
          (le_of_eq (by ring)))
      have reach : q ≤ (z*z)^(2^l) := by
        rw [Nat.pow_succ', Nat.pow_mul, Nat.pow_two] at enough
        exact enough
      have nextCap : t*(t*k)*(z*z) ≤ q*q*k := by
        rw [show t*(t*k)*(z*z) = t*z*(t*z)*k by ring]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul tz tz)
      have next := ih (Nat.mul_pos zp zp) reach nextCap
      exact ⟨⟨room,next.1⟩,le_rfl,next.2⟩

theorem draws_three {n q h x t : ℕ} (nq : n ≤ q^4) (xh : x ≤ h^2) (hq : h ≤ q)
    (hp : 2 ≤ h) (tq : t ≤ q) :
    t * draws n x (t*(q^2*h)) ≤ 2*(q^2*h) := by
  let k := q^2*h
  have qp : 0 < q := by omega
  have kp : 0 < k := Nat.mul_pos (Nat.pow_pos qp) (by omega)
  let a := n / (t*k+1)
  have r : a * (t*k) ≤ n :=
    (Nat.mul_le_mul_left a (Nat.le_succ _)).trans (Nat.div_mul_le_self ..)
  have left : t*x*a ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ kp
    calc
      _ = x * (a * (t*k)) := by ring
      _ ≤ h^2 * q^4 := Nat.mul_le_mul xh (r.trans nq)
      _ = k*k := by unfold k; ring
  have right : t*x ≤ k := by
    calc
      _ ≤ q*h^2 := Nat.mul_le_mul tq xh
      _ = q*h*h := by ring
      _ ≤ k := Nat.mul_le_mul_right _ (by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ hq)
  change t*(x*(a+1)) ≤ 2*k
  rw [← Nat.mul_assoc,Nat.mul_succ,Nat.two_mul]
  exact Nat.add_le_add left right

theorem three_budget {n q h x : ℕ} (nq : n ≤ q^4) (xh : x ≤ h^2) (hq : h ≤ q)
    (hp : 2 ≤ h) (z l : ℕ) :
    let p := three q (q^2*h) z l
    p.budget .three .three n (draws n x) ≤ (3*l+4)*(q^2*h)*n ∧
    p.views ≤ l*q+1 ∧ p.factor + 1 ≤ 2*4^l := by
  let k := q^2*h
  have qp : 0 < q := by omega
  have qk : q ≤ k := by
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) q).trans (by
      simpa using Nat.mul_le_mul_left (q^2) (show 1 ≤ h by omega))
  have stop (i : ℕ) :
      (base k).budget .three .three n (draws n x) ≤ (3*i+4)*k*n ∧
      (base k).views ≤ i*q+1 ∧ (base k).factor + 1 ≤ 2*4^i := by
    have a := draws_three nq xh hq hp (show 1 ≤ q by omega)
    rw [Nat.one_mul, Nat.one_mul] at a
    refine ⟨?_,by simp [views],?_⟩
    · change n + draws n x k * n + n*k ≤ _
      rw [show n + draws n x k * n + n*k = (1 + draws n x k + k)*n by ring]
      exact Nat.mul_le_mul_right _ (by rw [Nat.add_mul]; unfold k at *; omega)
    · change 2 ≤ 2*4^i
      simpa using Nat.mul_le_mul_left 2 (Nat.pow_pos (by decide : 0 < 4) (n := i))
  induction l generalizing z with
  | zero => exact stop 0
  | succ l ih =>
    dsimp only
    rw [three]
    split
    · exact stop _
    · obtain ⟨a,b,c⟩ := ih (z*z)
      have tq := Nat.div_le_self q z
      have r := draws_three nq xh hq hp tq
      refine ⟨?_,?_,?_⟩
      · rw [budget]
        have term : q/z * Mode.three.cost n (draws n x (q/z*k)) ≤ 3*k*n := by
          change q/z * (n + draws n x (q/z*k)*n) ≤ _
          rw [show q/z * (n + draws n x (q/z*k)*n) =
            (q/z + q/z * draws n x (q/z*k))*n by ring]
          apply Nat.mul_le_mul_right
          change q/z * draws n x (q/z*k) ≤ 2*k at r
          omega
        exact (Nat.add_le_add term a).trans (le_of_eq (by unfold k; ring))
      · rw [views, Nat.succ_mul]; omega
      · rw [factor,Nat.pow_succ 4]; omega

end DynamicSpanners.Plan
