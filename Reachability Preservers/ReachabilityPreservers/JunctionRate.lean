import ReachabilityPreservers.RootService

namespace ReachabilityPreservers.MDGC
open Finset Density

def allowance (h c : ℕ) := 6*(c+6)+24 + 16*count h*4
def scaleFactor (h c n J : ℕ) := allowance h c * (max J (bits n))^2
def constant (h c b C : ℕ) := (24*allowance h c)^b*(C+(3*b)^(3*b))

theorem logarithm {n : ℕ} (hn : 0 < n) : levels (n^2)+1 ≤ 4*bits n := by
  have t : n < 2^bits n := Nat.lt_pow_succ_log_self (by decide) n
  have x : 2*n^2 < 2^(2*bits n+1) := by
    rw [pow_succ 2 (2*bits n),mul_comm 2 (bits n),pow_mul,mul_comm (2:ℕ) (n^2)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left t (by decide)) (by decide)
  have z := Nat.log_lt_of_lt_pow (by positivity) x
  have p : 0 < bits n := Nat.succ_pos _
  change Nat.log 2 (2*n^2)+1+1 ≤ _
  omega

theorem allowance_bound {n : ℕ} (hn : 0 < n) (h c J : ℕ) :
    Rounding.rate n (c+3) ≤ scaleFactor h c n J ∧ loss h (n^2)*J ≤ scaleFactor h c n J := by
  let M := max J (bits n)
  have u : bits n ≤ M := le_max_right _ _

  constructor
  · exact Nat.mul_le_mul (Nat.le_add_right _ (16*count h*4))
      (u.trans (Nat.le_self_pow (by decide) _))
  calc
    _ ≤ 16*count h*(4*M)*M :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ((logarithm hn).trans (Nat.mul_le_mul_left 4 u)))
        (le_max_left _ _)
    _ = 16*count h*4*M^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem growth {n J C b : ℕ} (hn : 0 < n) (hb : 0 < b) (hj : J^(3*b) ≤ C*n) (h c : ℕ) :
    factor n (scaleFactor h c n J)^b ≤ constant h c b C*n := by
  let M := max J (bits n)
  have p : 1 ≤ bits n := Nat.succ_pos _
  have t : 2*bits n+1 ≤ 3*M := by unfold M; omega
  have z : M^(3*b) ≤ (C+(3*b)^(3*b))*n := by
    rw [add_mul]
    rcases le_total J (bits n) with x|x
    · rw [show M = _ from max_eq_right x]
      exact (log_absorb hn (by positivity)).trans (Nat.le_add_left _ _)
    rw [show M = _ from max_eq_left x]
    exact hj.trans (Nat.le_add_right _ _)
  calc
    _ ≤ (8*(allowance h c*M^2)*(3*M))^b := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ t) _
    _ = (24*allowance h c*M^3)^b := by ring
    _ = (24*allowance h c)^b*M^(3*b) := by rw [mul_pow,pow_mul]
    _ ≤ _ := by rw [constant,mul_assoc]; exact Nat.mul_le_mul_left _ z

variable {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V] {G P H : Graph V}
    {X : Solutions V} {Y : Rounding.Tables V} {h J C b : ℕ}

/-- Conditional end-to-end bound. Neither LP solver nor a height theorem
is implicit in this statement. No extra random choices at the root step. -/
theorem ratio (hn : 2 ≤ Fintype.card V) (hb : 0 < b) (c : ℕ)
    (ht : Height G P h J) (hj : J^(3*b) ≤ C*Fintype.card V)
    (tree : Solver G P h X) (short : Rounding.Optimizer G P Y)
    (opt : SteinerOptimal G P H) :
    let n := Fintype.card V
    let Z := Joint.law G P c (Rounding.smallLaw G P Y (family X h) c)
    0 < Z.card ∧ (∀ A ∈ Z, Preserves G A P) ∧
    n^c * (Z.filter fun A =>
      coefficient b (Joint.excess (constant h c b C) b c) * n^(4*b+7) * H.card^(7*b)
        < A.card^(7*b)).card ≤ Z.card := by
  have pos : 0 < Fintype.card V := by omega
  obtain ⟨a,d⟩ := allowance_bound pos h c J
  exact Rounding.ratio hn short (junctions ht tree d c) opt hb a (growth pos hb hj h c)
end ReachabilityPreservers.MDGC
