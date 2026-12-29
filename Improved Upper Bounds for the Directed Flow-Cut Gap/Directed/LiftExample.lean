import Directed.LiftBudget
namespace Directed.Potential.Example
open Finset Witness
abbrev N := Fin 5
def arc (i j : N) := (i=0 ∧ (j=1 ∨ j=3)) ∨ (i=1 ∧ j=2) ∨ ((i=2 ∨ i=3) ∧ j=4)
instance : DecidableRel arc := by unfold arc; infer_instance
def weight (k i : N) : ℚ := if i=k ∨ i=3 then 1 else 0
def level (k i : N) : ℚ := if i=4 ∨ k=1 ∧ i=2 then 1 else 0

theorem witness {k : N} (h : k=1 ∨ k=2) : Label arc (weight k) (level k) 0 4 := by
  constructor
  · intro i; unfold level; split <;> norm_num
  · intro i; unfold level; split <;> norm_num
  · intro i j e
    rcases e with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ <;>
      rcases h with rfl|rfl <;> decide +kernel
  · intro j e
    have hj : j = 1 ∨ j = 3 := by simpa [arc] using e
    rcases hj with rfl|rfl <;> simp [level]
  · simp [level]
  decide +kernel

theorem low (w : N → ℚ) (h : Far arc w 0 4) (u : ∀ j, 0 ≤ w j) :
    2 ≤ ∑ j ∈ (univ : Finset N), w j := by
  have a := h {1,2} (.step (v:=1) (by decide +kernel) (by decide +kernel)
    (.step (v:=2) (by decide +kernel) (by decide +kernel) (.edge (by decide +kernel))))
  have b := h {3} (.step (v:=3) (by decide +kernel) (by decide +kernel) (.edge (by decide +kernel)))
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ ({1,2,3} : Finset N))
    (fun i _ _ => u i)
  simp at a b le
  linarith

theorem attained {k : N} (h : k=1 ∨ k=2) :
    Original arc univ 0 4 1 (weight k) ∧ (∑ j, weight k j) = 2 ∧
      ∀ x, Original arc univ 0 4 1 x → ∑ j, weight k j ≤ ∑ j, x j := by
  have nn (i) : 0 ≤ weight k i := by unfold weight; split <;> norm_num
  have e : (∑ j, weight k j) = 2 := by rcases h with rfl|rfl <;> decide +kernel
  refine ⟨⟨nn,?_,by simp,label_far (witness h) nn⟩,e,fun x hx => e.le.trans (low x hx.far hx.lo)⟩
  intro i _
  unfold weight
  split <;> norm_num

theorem general : Emit.needs arc univ 0 4 1 = true := by
  have left : Can arc {1,2} 0 4 := .step (v:=1) (by decide +kernel) (by decide +kernel)
    (.step (v:=2) (by decide +kernel) (by decide +kernel) (.edge (by decide +kernel)))
  have right : Can arc {3} 0 4 := .step (v:=3) (by decide +kernel) (by decide +kernel) (.edge (by decide +kernel))
  apply decide_eq_true
  refine ⟨left.mono (subset_univ _),?_⟩
  rintro ⟨_,i,h⟩
  have m := (mem_filter.mp h).2
  by_cases t : i = 3
  · subst i; exact m (left.mono (subset_erase.mpr ⟨subset_univ _,by decide +kernel⟩))
  exact m (right.mono (subset_erase.mpr ⟨subset_univ _,by simpa using t⟩))

def removed (k : N) (t : ℚ) := hit univ (weight k) (Program.metric arc (weight k) 0) t

theorem distinct {t : ℚ} (a : 0 ≤ t) (b : t < 1) :
    (1:N) ∈ removed 1 t ∧ (1:N) ∉ removed 2 t := by
  have eq (k : N) (hk : k=1 ∨ k=2) : Program.metric arc (weight k) 0 1 = 0 := by
    have q := (attained hk).1
    exact le_antisymm (by simpa using Program.metric_le q.lo (.edge (by decide +kernel) : Can arc ∅ 0 1))
      ((Program.metric_label q.lo q.far).lo 1)
  simp only [removed,hit,mem_filter,mem_univ,true_and,eq 1 (.inl rfl),eq 2 (.inr rfl),zero_add]
  have z : weight 2 1 = 0 := by decide +kernel
  rw [z, show weight 1 1 = 1 from by decide +kernel]
  exact ⟨⟨a,b⟩,fun q => (not_lt.mpr a) q.2⟩

theorem switch : Maker.logarithmic 5 5 2 = true := by decide +kernel
end Directed.Potential.Example
