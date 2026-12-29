import OccStep
namespace GraphRegularity.Occ
open GraphRegularity.RefineRun GraphRegularity.Uniform
variable {V : Type} {n : ℕ} [Fintype V] [Nonempty V]

structure Log (V : Type) where
  current : Part V
  best : Part V
  score : ℚ
  cost : ℕ
  calls : ℕ

/-- Visit each stage once. On equal scores keep the first minimizer. -/
def run (c : Config V n) : ℕ → Log V
  | 0 => ⟨first V,first V,0,0,0⟩
  | i+1 =>
    let l := run c i
    let t := tick c l.current
    let w := if i = 0 ∨ t.score < l.score then (l.current,t.score) else (l.best,l.score)
    ⟨t.next,w.1,w.2,l.cost + t.cost + 2,l.calls+t.calls⟩

variable {c : Config V n} {G : Graph V} {Q : Mat V → Cut V}
theorem live (ok : Correct c G Q) (i : ℕ) : Same (run c i).current.state (track c G Q i) := by
  induction i with
  | zero =>
    have h : track c G Q 0 = start V := by unfold track; split <;> rfl
    rw [h]
    exact fun _ _ => ⟨fun _ => rfl,fun _ => rfl⟩
  | succ i ih => exact (take_step ok _ ih).1

theorem replace (c : Config V n) (i : ℕ)
    (a : i = 0 ∨ (tick c (run c i).current).score < (run c i).score) :
    (run c (i+1)).best = (run c i).current ∧
    (run c (i+1)).score = (tick c (run c i).current).score := by
  rw [run]
  dsimp only
  rw [ite_eq_left a]
  exact ⟨rfl,rfl⟩

theorem retain (c : Config V n) (i : ℕ)
    (a : ¬ (i = 0 ∨ (tick c (run c i).current).score < (run c i).score)) :
    (run c (i+1)).best = (run c i).best ∧
    (run c (i+1)).score = (run c i).score := by
  rw [run]
  dsimp only
  rw [ite_eq_right a]
  exact ⟨rfl,rfl⟩

theorem selected (ok : Correct c G Q) {k : ℕ} (hk : 0 < k) :
    (∃ j < k, Same (run c k).best.state (track c G Q j)) ∧
    ((run c k).score:ℝ) = price c G Q (run c k).best.state := by
  induction k with
  | zero => omega
  | succ i ih =>
    have h := live ok i
    by_cases a : i = 0 ∨ (tick c (run c i).current).score < (run c i).score
    · rw [(replace _ _ a).1,(replace _ _ a).2]
      exact ⟨⟨i,Nat.lt_succ_self _,h⟩,(take_step ok _ h).2.2⟩
    · obtain ⟨⟨j,hj,rel⟩,he⟩ := ih (Nat.pos_of_ne_zero (not_or.mp a).1)
      rw [(retain _ _ a).1,(retain _ _ a).2]
      exact ⟨⟨j,Nat.lt_succ_of_lt hj,rel⟩,he⟩

theorem minimum (ok : Correct c G Q) {k i : ℕ} (hi : i < k) :
    ((run c k).score:ℝ) ≤ price c G Q (track c G Q i) := by
  induction k with
  | zero => omega
  | succ j ih =>
    have hit := (take_step ok _ (live ok j)).2.1
    by_cases a : j = 0 ∨ (tick c (run c j).current).score < (run c j).score
    · rw [(replace _ _ a).2]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · have e := a.resolve_left (by omega)
        exact (Rat.cast_le.mpr e.le).trans (ih h)
      · exact hit.le
    · rw [(retain _ _ a).2]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact ih h
      · exact (Rat.cast_le.mpr (le_of_not_gt (not_or.mp a).2)).trans hit.le

theorem optimal (ok : Correct c G Q) {k i : ℕ} (hi : i < k) :
    price c G Q (run c k).best.state ≤ price c G Q (track c G Q i) := by
  rw [← (selected ok (Nat.zero_lt_of_lt hi)).2]
  exact minimum ok hi

end GraphRegularity.Occ
