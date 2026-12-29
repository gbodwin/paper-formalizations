import VFTEmulators.JointBound

namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 800000

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {N : V → Finset V}
  {x y : V} {F : Finset V} {d f : ℕ} {four : Bool}
local notation "n₀" => Fintype.card V

def threshold (four : Bool) (n f : ℕ) :=
  if four then max (2*f) (scale n f true) else scale n f false

theorem corrected (four : Bool) (n f : ℕ) : scaleOK four n f (threshold four n f) := by
  cases four
  · exact (scale_exact n f false).1
  simp only [threshold,scaleOK,ite_true]
  exact ⟨le_trans (scale_exact n f true).1 (Nat.pow_le_pow_left (le_max_right _ _) 3),
    le_max_left ..⟩

theorem largeBranch {n : ℕ} (high : n ≤ f^2) : threshold true n f = 2*f := by
  have h : scale n f true ≤ 2*f := by
    by_contra! k
    have m : (2*f)^3 < n*f := (scale_exact n f true).2 _ k
    nlinarith only [m,Nat.mul_le_mul_right f high,Nat.zero_le (f^3)]
  exact max_eq_left h

omit [DecidableEq V] [Fintype V] in
theorem nonemptyOutput {H : Graph V} {r : ℕ} (e : Adj G x y)
    (a : Additive G H f r) : 0 < H.card := by
  by_contra! z
  have b := (a ∅ (by simp) x y (by simp) (by simp)).2
  have c : dist G unitW ∅ x y ≤ 1 := edge unitW (by simp) (by simp) e
  have q : (⊤:ℝ≥0∞) ≤ cost G H unitW ∅ x y := by
    apply le_dist
    intro w route
    cases route with
    | nil => exact (e.1 rfl).elim
    | cons _ m _ => exact (notMem_empty _ (card_eq_zero.mp (by omega : H.card = 0) ▸ m.2)).elim
  have i := q.trans (b.trans (add_le_add c le_rfl))
  simp at i

theorem zeroBudget (four : Bool) (e : Adj G x y) (N : V → Finset V) :
    threshold four n₀ 0 = 0 ∧ chance four n₀ 0 = 0 ∧
    prob (coins V) (chance four n₀ 0) (joint G N four 0 0) = 0 := by
  have h (b : Bool) : scale n₀ 0 b = 0 := by
    by_contra! k
    have m := (scale_exact n₀ 0 b).2 0 (Nat.pos_of_ne_zero k)
    simp at m
  have no (A : Graph V) : ¬ joint G N four 0 0 A := by
    rintro ⟨a,z⟩
    have s : (0:ℝ) < (output N A).card := by exact_mod_cast nonemptyOutput e a
    simp at z; simp [z] at s
  simp [threshold,h,chance,raw,prob,no]

end
end VFTEmulators.Bern
