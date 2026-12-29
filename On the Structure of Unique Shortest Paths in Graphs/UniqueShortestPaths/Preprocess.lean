import UniqueShortestPaths.LinearProgram
import UniqueShortestPaths.Segments
import UniqueShortestPaths.UndirectedFlow
import UniqueShortestPaths.Reduction

/-! Printed page 20, Corollary 3.11. The finite test rejects repeated
vertices before treating small families. The remaining case asks for
uniqueness of a feasible assignment. Appa [1] is a separate citation. -/
namespace UniqueShortestPaths.LP
variable {I V : Type*} [Fintype I]

inductive Action where
  | reject | accept | checkUniqueness
  deriving DecidableEq, Repr

def preprocess [DecidableEq V] (P : I → Path V) : Action :=
  if ∀ i, (P i).nodes.Nodup then
    if Fintype.card I ≤ 1 then .accept else .checkUniqueness
  else .reject

variable [Fintype V]

theorem small (P : I → Path V) (hs : ∀ i, (P i).Simple)
    (hk : Fintype.card I ≤ 1) : Strong P := by
  have ht : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hk
  refine ⟨used P,fun _ => 1,fun i => ⟨⟨Path.simple_proper (hs i),
    fun _ he => ⟨i,he⟩⟩,?_⟩⟩
  intro q hq h1 h2 hn
  exfalso
  apply hn
  apply Path.eq_of_uses (hs i) hq.1 h1 h2
  intro e he
  obtain ⟨j,hj⟩ := hq.2 e he
  rwa [Subsingleton.elim i j]

theorem preprocess_correct [DecidableEq V] (P : I → Path V) :
    Strong P ↔ match preprocess P with
      | .reject => False
      | .accept => True
      | .checkUniqueness => ∃! x, Feasible P x := by
  by_cases hs : ∀ i, (P i).nodes.Nodup
  · by_cases hk : Fintype.card I ≤ 1
    · rw [preprocess,ite_eq_left hs,ite_eq_left hk]; exact iff_true_intro (small P hs hk)
    rw [preprocess,ite_eq_left hs,ite_eq_right hk]; exact reduction P hs (by omega)
  rw [preprocess,ite_eq_right hs]; exact iff_false_intro (fun h => hs (strong_regular h).1)

noncomputable section
open Finset
open scoped Classical

/-- One coefficient per variable, equal to one off the prescribed support. -/
def score (P : I → Path V) : Assignment P →ₗ[ℝ] ℝ where
  toFun x := ∑ a : Variables P, if (P a.2).flow a.1.val = 0 then x a else 0
  map_add' x y := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    split <;> simp
  map_smul' c x := by
    simp only [RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro a _
    split <;> simp

theorem baseline (P : I → Path V) : score P (prescribed P) = 0 := by
  apply sum_eq_zero
  intro a _
  change (if (P a.2).flow a.1.val = 0 then (P a.2).flow a.1.val else 0) = 0
  split <;> simp_all

theorem detect {P : I → Path V} (hs : ∀ i, (P i).Simple)
    {x : Assignment P} (hx : Feasible P x) (hz : score P x ≤ 0) : x = prescribed P := by
  have hr := (feasible_iff x).mp hx
  rw [← restrict_extend x]
  suffices extend P x = multiflow P by rw [this]; rfl
  funext i
  apply supported_unique (hs i) (hr.1 i) (hr.2.1 i)
  intro e he
  by_contra h
  have h0 := le_antisymm (le_of_not_gt h) ((P i).nonneg e)
  have ha := hr.support i e he
  have hp : 0 < score P x := by
    apply sum_pos'
    · intro a _
      split
      · exact hx (.inl (.inr a))
      exact le_rfl
    refine ⟨(⟨e,ha⟩,i),mem_univ _,?_⟩
    simp only [h0,ite_true]
    simpa only [extend,dite_eq_left ha] using he
  exact hz.not_gt hp

def Maximum (P : I → Path V) (x : Assignment P) :=
  Feasible P x ∧ ∀ y, Feasible P y → score P y ≤ score P x

theorem attained (P : I → Path V) : ∃ x, Maximum P x := by
  let top : Assignment P := fun a => ∑ i, prescribed P (a.1,i)
  have closed : IsClosed {x | Feasible P x} := by
    unfold Feasible
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    rintro ((v|a)|e)
    · exact isClosed_eq (lhs P (.inl (.inl v))).continuous_of_finiteDimensional continuous_const
    · exact isClosed_le continuous_const (lhs P (.inl (.inr a))).continuous_of_finiteDimensional
    exact isClosed_eq (lhs P (.inr e)).continuous_of_finiteDimensional continuous_const
  have hc : IsCompact {x | Feasible P x} := by
    apply (isCompact_Icc (a := (0 : Assignment P)) (b := top)).of_isClosed_subset closed
    intro x hx
    refine ⟨fun a => hx (.inl (.inr a)),fun a => ?_⟩
    have h : (∑ j, x (a.1,j)) = top a := hx (.inr a.1)
    exact (single_le_sum (f := fun i => x (a.1,i))
      (fun i _ => hx (.inl (.inr (a.1,i)))) (mem_univ a.2)).trans h.le
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ⟨_,known_feasible P⟩
    (score P).continuous_of_finiteDimensional.continuousOn
  exact ⟨x,hx,fun _ hy => hm hy⟩

/-- One LP suffices whenever preprocessing calls for it. Every maximizing
assignment yields the same decision. No oracle for uniqueness is required. -/
theorem corollary_3_11 [DecidableEq V] (P : I → Path V) :
    (∃ x, Maximum P x) ∧
    ∀ x, Maximum P x → (Strong P ↔ match preprocess P with
      | .reject => False
      | .accept => True
      | .checkUniqueness => score P x = 0) := by
  refine ⟨attained P,fun x hx => ?_⟩
  rw [preprocess_correct]
  by_cases hs : ∀ i, (P i).nodes.Nodup
  · by_cases hk : Fintype.card I ≤ 1
    · rw [preprocess,ite_eq_left hs,ite_eq_left hk]
    rw [preprocess,ite_eq_left hs,ite_eq_right hk]
    change (∃! y, Feasible P y) ↔ score P x = 0
    constructor
    · intro hu
      rw [hu.unique hx.1 (known_feasible P),baseline]
    intro hz
    exact ⟨_,known_feasible P,fun y hy => detect hs hy ((hx.2 y hy).trans hz.le)⟩
  rw [preprocess,ite_eq_right hs]

end
end UniqueShortestPaths.LP
