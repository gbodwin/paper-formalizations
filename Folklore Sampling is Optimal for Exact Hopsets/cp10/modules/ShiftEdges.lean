import ShiftLaw
namespace BH.Source
open MeasureTheory Finset
open Classical

def Row (M : ℕ) (p : Point) := p.1 = 0 ∧ (∃ t : ℤ, p.2 = t) ∧ 1 ≤ p.2 ∧ p.2 ≤ M

noncomputable def height (u : ℕ → ℝ) (i : ℕ) (p : Point) :=
  p.2 + ∑ j ∈ range (i+1),u j

noncomputable def vertical (u : ℕ → ℝ) (i : ℕ) (p r : Point) :=
  height u (i+1) r - height u i p

def edge4 (M C : ℕ) (u : ℕ → ℝ) (i : ℕ) (p r : Point) (cost : ℝ) :=
  Row M p ∧ Row M r ∧ (∃ z : ℤ, 0 ≤ z ∧ z ≤ C ∧
    vertical u i p r = z + u (i+1)) ∧ cost = (vertical u i p r)^2

theorem vertical_eq (u : ℕ → ℝ) (i : ℕ) (p r : Point) :
    vertical u i p r = r.2-p.2+u (i+1) := by
  unfold vertical height
  rw [sum_range_succ u (i+1)]
  ring

theorem edge4_iff (M C : ℕ) (u : ℕ → ℝ) (i : ℕ) (p r : Point) (c : ℝ) :
    edge4 M C u i p r c ↔
    Row M p ∧ Row M r ∧ (∃ z : ℤ, 0 ≤ z ∧ z ≤ C ∧ r.2-p.2 = z) ∧
      c = (r.2-p.2+u (i+1))^2 := by
  simp [edge4,vertical_eq]

def Route4 (M C m : ℕ) (u : ℕ → ℝ) (P : ℕ → Point) : Prop :=
  (∀ i ≤ m, Row M (P i)) ∧
  ∀ i < m, edge4 M C u i (P i) (P (i+1)) ((vertical u i (P i) (P (i+1)))^2)

noncomputable def rise (u : ℕ → ℝ) (P : ℕ → Point) (i : ℕ) :=
  vertical u i (P i) (P (i+1))
noncomputable def weight4 (m : ℕ) (u : ℕ → ℝ) (P : ℕ → Point) :=
  ∑ i ∈ range m, (rise u P i)^2

theorem telescopes4 (u : ℕ → ℝ) (P : ℕ → Point) (m : ℕ) :
    ∑ i ∈ range m, rise u P i = height u m (P m) - height u 0 (P 0) :=
  sum_range_sub (fun i => height u i (P i)) m

theorem near_unique {z : ℤ} {u d : ℝ} (h : |(z:ℝ)+u-d| < 1/2) (v : ℤ) :
    |(z:ℝ)+u-d| ≤ |(v:ℝ)+u-d| ∧ (|(v:ℝ)+u-d| = |(z:ℝ)+u-d| → v = z) := by
  by_cases e : v = z
  · subst v; exact ⟨le_rfl, fun _ => rfl⟩
  have far : 1/2 < |(v:ℝ)+u-d| := by
    by_contra! hv
    have x := abs_lt.mp h
    have y := abs_le.mp hv
    rcases lt_or_gt_of_ne e with hlt|hlt
    · have le : (v:ℝ)+1 ≤ z := by exact_mod_cast (show v+1 ≤ z by omega)
      linarith
    have le : (z:ℝ)+1 ≤ v := by exact_mod_cast (show z+1 ≤ v by omega)
    linarith
  exact ⟨(h.trans far).le,fun he => False.elim ((h.trans far).ne he.symm)⟩

def Geodesic4 (M C m : ℕ) (u : ℕ → ℝ) (P : ℕ → Point) : Prop :=
  Route4 M C m u P ∧ ∀ Q, Route4 M C m u Q → Q 0 = P 0 → Q m = P m →
    weight4 m u Q ≤ weight4 m u P → ∀ i ≤ m, Q i = P i

theorem strict_path4 (M C m : ℕ) (u : ℕ → ℝ) (P : ℕ → Point) (d : ℝ)
    (hp : Route4 M C m u P) (near : ∀ i < m, |rise u P i - d| < 1/2) :
    Geodesic4 M C m u P := by
  refine ⟨hp,?_⟩
  intro Q hq first last cheap
  have step (i : ℕ) (hi : i ∈ range m) : |rise u P i - d| ≤ |rise u Q i - d| ∧
      (|rise u Q i - d| = |rise u P i - d| → rise u Q i = rise u P i) := by
    have l := mem_range.mp hi
    obtain ⟨z,_,_,ez⟩ := (hp.2 i l).2.2.1
    obtain ⟨v,_,_,ev⟩ := (hq.2 i l).2.2.1
    have h := near i l
    unfold rise at h ⊢
    rw [ez] at h
    rw [ez,ev]
    exact ⟨(near_unique h v).1,fun e => by rw [(near_unique h v).2 e]⟩
  have sums : ∑ i ∈ range m, rise u Q i = ∑ i ∈ range m, rise u P i := by
    rw [telescopes4,telescopes4,first,last]
  have c := BH.centered (range m) d (rise u Q) (rise u P) (fun i hi => (step i hi).1) sums
  have eq := c.2.mp (le_antisymm c.1 cheap)
  intro i hi
  induction i with
  | zero => exact first
  | succ i ih =>
    have l : i ∈ range m := mem_range.mpr hi
    have same := (step i l).2 (eq i l).symm
    unfold rise at same
    rw [vertical_eq,vertical_eq,ih (by omega)] at same
    exact Prod.ext ((hq.1 _ hi).1.trans (hp.1 _ hi).1.symm) (by linarith)

end BH.Source
