import OnlineReachabilityPreservers.LastArcResidual

/-! At each round keep occurrences that still have witnesses after
excluding any b rows, and after excluding any b earlier blocks.
These two tests may use different triangles. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {src rows : Fin p → List (Fin n)} {i j c a : Fin p} {x y z t : Fin n}

open Comparison
open scoped Classical
variable {original : Family n p} {b r d : ℕ}

def column (src : Family n p) (W : ℕ) (e : Fin p × Fin n) : Fin (n+1) :=
  ⟨min n (block src W e.1 e.2), Nat.lt_succ_of_le (min_le_left ..)⟩

noncomputable def peel (src rows : Family n p) (W b : ℕ) (i : Fin p) :=
  (rows i).filter fun y => decide (¬ Covered src rows W b Prod.fst i y ∧
    ¬ Covered src rows W b (column src W) i y)

theorem charge (src rows : Family n p) (W b : ℕ) :
    mass rows ≤ mass (peel src rows W b) + mass (pool src rows W b Prod.fst) +
      mass (pool src rows W b (column src W)) := by
  unfold mass
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold peel pool
  induction rows i with
  | nil => simp
  | cons y l ih =>
    by_cases h : Covered src rows W b Prod.fst i y <;>
      by_cases g : Covered src rows W b (column src W) i y <;>
      simp only [List.length_cons,List.filter_cons,decide_eq_true_eq,ite_true,ite_false,h,g,
        not_true_eq_false,not_false_eq_true,and_false,false_and,and_self] <;> omega

noncomputable def level (src rows : Family n p) (W b : ℕ) : ℕ → Family n p
  | 0 => rows
  | d+1 => peel src (level src rows W b d) W b

theorem below (src rows : Family n p) (W b d : ℕ) (i : Fin p) :
    (level src rows W b d i).Sublist (rows i) := by
  induction d with
  | zero => exact List.Sublist.refl _
  | succ d ih => exact List.filter_sublist.trans ih

theorem Thick.retain (h : Thick original src rows b r) (two : 2 ≤ r) (bound : 4*d ≤ r) :
    let M := mass rows
    r*M ≤ r*mass (level src rows (mass original/p) b d) + 2*d*M := by
  intro M
  let W := mass original / p
  induction d with
  | zero => simp [level,M]
  | succ d ih =>
    let a := level src rows W b d
    have sub := below src rows W b d
    have low : mass a ≤ M := sum_le_sum fun i _ => (sub i).length_le
    have prev : r*M ≤ r*mass a + 2*d*M := ih (by omega)
    have pay : 4*d*M ≤ r*M := Nat.mul_le_mul_right _ (by omega)
    have half : M ≤ 2*mass a := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
      rw [show r * (2*mass a) = 2 * (r * mass a) by ring]
      rw [show 4*d*M = 2*(2*d*M) by ring] at pay
      omega
    have enough := half.trans (Nat.mul_le_mul_right (mass a) two)
    have x := (h a sub enough _ Prod.fst).le.trans low
    have y := (h a sub enough _ (column src W)).le.trans low
    have step := Nat.mul_le_mul_left r (charge src a W b)
    rw [Nat.mul_add,Nat.mul_add] at step
    change r*M ≤ r*mass (peel src a W b) + 2*(d+1)*M
    rw [show 2*(d+1)*M = 2*d*M + 2*M by ring]
    change r*mass (pool src a W b Prod.fst) ≤ M at x
    change r*mass (pool src a W b (column src W)) ≤ M at y
    omega

theorem Thick.half (h : Thick original src rows b r) (two : 2 ≤ r) (bound : 4*d ≤ r) :
    mass rows ≤ 2*mass (level src rows (mass original/p) b d) := by
  have keep := h.retain two bound
  have pay := Nat.mul_le_mul_right (mass rows) bound
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
  rw [show r * (2*mass (level src rows (mass original/p) b d)) =
    2 * (r * mass (level src rows (mass original/p) b d)) by ring]
  rw [show 4*d*mass rows = 2*(2*d*mass rows) by ring] at pay
  dsimp only at keep
  omega

end OnlineReachabilityPreservers.LastArc
