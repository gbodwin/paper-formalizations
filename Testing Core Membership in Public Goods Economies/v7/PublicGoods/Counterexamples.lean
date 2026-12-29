import PublicGoods.Tester
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Counterexamples

def swap : Economy Bool where
  u x i := x (!i)
  range := fun _ h => ⟨fun i => h.1 (!i),fun i => h.2 (!i)⟩
  cont := (continuous_pi fun i => continuous_apply (!i)).continuousOn
  ext := by
    intro x y _ _ h i he
    refine lt_of_le_of_ne (h.le _) (fun hi => h.ne ?_)
    ext j
    cases i <;> cases j <;> first | exact he | exact hi
  conc := fun _ => ⟨convex_Icc _ _, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩

def cap : Vec Bool := fun i => if i then 1 else 0

theorem cap_box : cap ∈ Box := by
  constructor <;> intro i <;> cases i <;> simp [cap]

theorem cap_core : swap.Core cap := by
  rintro C x ⟨⟨i,hi⟩,hx,hs,hu⟩
  have hn : false ∉ C := fun h => (hu false h).not_ge (hx.2 true)
  cases i with
  | false => exact hn hi
  | true => exact (hu true hi).ne (hs false hn).symm

theorem cap_improvement : swap.u cap < swap.u 1 := by
  constructor
  · intro i; cases i <;> simp [swap,cap]
  intro hn
  have h := hn true
  change (1:ℝ) ≤ 0 at h
  exact one_pos.not_ge h

theorem theorem9_counterexample :
    ∃ (E : Economy Bool) (a : Vec Bool), a ∈ Box ∧ E.Core a ∧ ¬ E.Pareto a :=
  ⟨swap,cap,cap_box,cap_core,fun h => h 1 ⟨zero_le_one,le_rfl⟩ cap_improvement⟩

theorem no_program_two_or_four {ι : Type} [Fintype ι] :
    ¬ ∃ v : Vec ι, v ≤ 0 ∧ ∑ i, v i = 1 := by
  rintro ⟨v,hv,he⟩
  have h : ∑ i, v i ≤ 0 := Finset.sum_nonpos fun i _ => hv i
  linarith

def identity : Economy Unit where
  u := id
  range := fun _ h => h
  cont := continuous_id.continuousOn
  ext := by
    intro x y _ _ h i he
    exact False.elim (h.ne (funext fun j => by cases j; cases i; exact he))
  conc := fun _ => ⟨convex_Icc _ _, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩

theorem identity_zero_not_core : ¬ identity.Core 0 := by
  intro h
  exact h univ 1 ⟨univ_nonempty,⟨zero_le_one,le_rfl⟩,by simp [Economy.Supported],
    fun _ _ => zero_lt_one⟩

end PublicGoods.Counterexamples
