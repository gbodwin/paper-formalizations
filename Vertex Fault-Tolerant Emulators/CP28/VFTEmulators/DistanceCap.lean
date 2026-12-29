import VFTEmulators.AlgorithmThree
namespace VFTEmulators.Finder
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {G H : Graph V} {F : Finset V}
  {w : Weight V} {x y : V} {a r : ℝ≥0∞} {b : ℕ}
local notation "N" => Fintype.card V

def closer (H : Graph V) (w : Weight V) (F : Finset V) (y : V) (r : ℝ≥0∞) :=
  univ.filter fun z => dist H w F z y < r

omit [DecidableEq V] in
theorem progress (hw : ∀ u v, w u v < ∞ → w u v ≤ b)
    (p : Route H w F x y a) (fin : a < ∞) (hr : r ≤ dist H w F x y) :
    r ≤ ((closer H w F y r).card : ℝ≥0∞)*b := by
  induction p generalizing r with
  | nil hx => exact hr.trans (by rw [self _ _ hx];exact zero_le)
  | @cons x z y c hx e tail ih =>
    obtain ⟨f,g⟩ := ENNReal.add_lt_top.mp fin
    by_cases l : r ≤ dist H w F z y
    · exact ih g l
    have lt := lt_of_not_ge l
    let D := dist H w F z y
    have sub : closer H w F y D ⊂ closer H w F y r := by
      refine ⟨fun i m => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp m).2).trans lt⟩,?_⟩
      intro h
      exact lt_irrefl D (mem_filter.mp (h (show z ∈ closer H w F y r from
        mem_filter.mpr ⟨mem_univ _,lt⟩))).2
    have count : (closer H w F y D).card + 1 ≤ (closer H w F y r).card := card_lt_card sub
    calc
      _ ≤ dist H w F x z + D := hr.trans (tri ..)
      _ ≤ b + ((closer H w F y D).card : ℝ≥0∞)*b := add_le_add
        ((edge w hx tail.start e).trans (hw x z f)) (ih g le_rfl)
      _ = ((↑((closer H w F y D).card+1) : ℝ≥0∞))*b := by push_cast;rw [add_mul,one_mul,add_comm]
      _ ≤ _ := mul_le_mul_left (by exact_mod_cast count) _

omit [DecidableEq V] in
theorem finite_cap (hw : ∀ u v, w u v < ∞ → w u v ≤ b)
    (h : dist H w F x y < ∞) : dist H w F x y ≤ (↑(N*b) : ℝ≥0∞) := by
  obtain ⟨a,p,fin⟩ : ∃ a, Route H w F x y a ∧ a < ∞ := by
    by_contra! no
    exact h.not_ge (le_dist no)
  rw [Nat.cast_mul]
  exact (progress hw p fin le_rfl).trans
    (mul_le_mul_left (by exact_mod_cast (closer H w F y (dist H w F x y)).card_le_univ) _)

omit [DecidableEq V] in
theorem cost_cap (h : cost G H unitW F x y < ∞) :
    cost G H unitW F x y ≤ (↑(N*N) : ℝ≥0∞) := by
  apply finite_cap (w := dist G unitW F) _ h
  intro u v hv
  simpa using finite_cap (b := 1) (fun _ _ _ => by simp [unitW]) hv

omit [DecidableEq V] in
theorem truncate (t : ℕ) : cost G H unitW F x y ≤ (↑(min t (N*N)) : ℝ≥0∞) ↔
    cost G H unitW F x y ≤ (t : ℝ≥0∞) := by
  have e : (↑(min t (N*N)) : ℝ≥0∞) = min (t : ℝ≥0∞) (↑(N*N)) := by
    rcases le_total t (N*N) with h|h
    · rw [min_eq_left h,min_eq_left (show (t:ℝ≥0∞) ≤ ↑(N*N) by exact_mod_cast h)]
    rw [min_eq_right h,min_eq_right (show (↑(N*N):ℝ≥0∞) ≤ t by exact_mod_cast h)]
  rw [e,le_min_iff]
  exact ⟨And.left,fun h => ⟨h,cost_cap (h.trans_lt (ENNReal.natCast_lt_top _))⟩⟩
end
end VFTEmulators.Finder
