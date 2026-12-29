import Additive.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AdditiveLB.Box
open Finset
abbrev Dir (d m : ℕ) := Fin d → Fin m
abbrev Pair (d k m : ℕ) := Dir d m × (Fin d → Fin (k*m)) × Fin (m^2)
abbrev Point (d k m : ℕ) := (Fin d → Fin (2*(k*m))) × Fin ((d+2)*k*m^2)
variable {d k m : ℕ}

def sq (a : Dir d m) := ∑ j, (a j).val ^ 2
def rise (a : Dir d m) := (d+1)*m^2 - sq a

theorem size (a : Dir d m) : sq a ≤ d*m^2 := by
  unfold sq
  calc
    _ ≤ ∑ _ : Fin d, m^2 := sum_le_sum fun j _ ↦ Nat.pow_le_pow_left (a j).isLt.le _
    _ = _ := by simp

theorem rise_lo (a : Dir d m) : m^2 ≤ rise a := by
  unfold rise
  rw [Nat.add_mul, one_mul]
  have := size a
  omega

def atStep (hk : 0 < k) (p : Pair d k m) (i : ℕ) : Point d k m :=
  (fun j ↦ ⟨(p.2.1 j).val + min i k * (p.1 j).val, by
    have := Nat.mul_le_mul (min_le_right i k) (p.1 j).isLt.le
    have := (p.2.1 j).isLt
    omega⟩,
   ⟨p.2.2.val + min i k * rise p.1, by
    have h := Nat.mul_le_mul (min_le_right i k)
      (show rise p.1 ≤ (d+1)*m^2 from Nat.sub_le _ _)
    have g := Nat.le_mul_of_pos_left (m^2) hk
    have e : (d+2)*k*m^2 = k*((d+1)*m^2) + k*m^2 := by ring
    have := p.2.2.isLt
    omega⟩)

def score (a : Dir d m) (x : Point d k m) :=
  x.2.val + ∑ j, 2*(a j).val * (x.1 j).val

def inc (a b : Dir d m) := rise b + ∑ j, 2*(a j).val * (b j).val

theorem expose (a b : Dir d m) : inc a b ≤ inc a a ∧ (inc a b = inc a a → b = a) := by
  have h (x : Dir d m) : rise x + sq x = (d+1)*m^2 := by
    unfold rise
    rw [Nat.add_mul, one_mul]
    have := size x
    omega
  have le (j : Fin d) (_ : j ∈ univ) :
      2*(a j).val*(b j).val ≤ (a j).val^2 + (b j).val^2 := by
    nlinarith [sq_nonneg ((a j).val - (b j).val : ℤ)]
  have u := sum_le_sum le
  rw [sum_add_distrib] at u
  have v : (∑ j, 2*(a j).val*(a j).val) = 2 * sq a := by
    unfold sq
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  unfold inc
  rw [v]
  have ha := h a
  have hb := h b
  unfold sq at *
  refine ⟨by omega, fun e ↦ ?_⟩
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [sum_add_distrib]; omega)
  funext j
  apply Fin.ext
  have w := eq j (mem_univ _)
  rcases lt_trichotomy (b j).val (a j).val with lt|ee|gt
  · nlinarith
  · exact ee
  · nlinarith

theorem formula (hk : 0 < k) (a : Dir d m) (p : Pair d k m) (i : ℕ) (hi : i ≤ k) :
    score a (atStep hk p i) = score a (atStep hk p 0) + i * inc a p.1 := by
  simp only [score, atStep, inc, min_eq_left hi, Nat.zero_min, zero_mul, add_zero, mul_add,
    sum_add_distrib, mul_sum]
  simp only [← mul_assoc, mul_comm _ i]
  ring

theorem identify (hk : 0 < k) (p q : Pair d k m) (i j : ℕ)
    (hi : i ≤ k) (hj : j ≤ k) (e : atStep hk q i = atStep hk p j)
    (ha : q.1 = p.1) : q = p := by
  have last := congrArg (fun x : Point d k m ↦ x.2.val) e
  simp only [atStep, min_eq_left hi, min_eq_left hj, ha] at last
  have hi' := q.2.2.isLt
  have hj' := p.2.2.isLt
  have hr := rise_lo p.1
  have ij : i = j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · have t := Nat.mul_le_mul_right (rise p.1) lt
      rw [Nat.succ_mul] at t
      omega
    · exact eq
    · have t := Nat.mul_le_mul_right (rise p.1) gt
      rw [Nat.succ_mul] at t
      omega
  subst j
  refine Prod.ext ha (Prod.ext ?_ (Fin.ext (by omega)))
  funext l
  have t := congrArg (fun x : Point d k m ↦ (x.1 l).val) e
  simp only [atStep, ha] at t
  exact Fin.ext (Nat.add_right_cancel t)

def build (d k m : ℕ) (hk : 0 < k) : Base (Point d k m) (Pair d k m) k where
  pos := atStep hk
  score p := score p.1
  step p := inc p.1 p.1
  positive p := by
    have := rise_lo p.1
    have := p.2.2.isLt
    unfold inc
    omega
  straight p := formula hk p.1 p
  bound p q i hi := by
    rw [formula hk _ _ _ hi, formula hk _ _ _ hi.le, Nat.succ_mul]
    have := (expose p.1 q.1).1
    omega
  mono p q i hi := by
    rw [formula hk _ _ _ hi.le, formula hk _ _ _ hi, Nat.succ_mul]
    omega
  owner p q i j hi hj e h := by
    rw [formula hk _ _ _ hi, formula hk _ _ _ hi.le, Nat.succ_mul] at h
    exact identify hk p q _ _ hi hj e ((expose p.1 q.1).2 (by omega))

end AdditiveLB.Box
