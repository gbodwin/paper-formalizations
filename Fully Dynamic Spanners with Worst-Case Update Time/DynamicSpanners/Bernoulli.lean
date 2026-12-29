import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace DynamicSpanners.Bernoulli
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Probability of the exact subset S when all vertices in A have independent
inclusion probability p. Only subsets of A are summed. -/
def mass (p : ℝ) (A S : Finset V) := p^S.card * (1-p)^(A \ S).card

def prob (p : ℝ) (A : Finset V) (P : Finset V → Prop) :=
  ∑ S ∈ A.powerset.filter P, mass p A S

theorem prob_eq (p : ℝ) (A : Finset V) (P : Finset V → Prop) [d : DecidablePred P] :
    prob p A P = ∑ S ∈ A.powerset.filter P, mass p A S := by
  have e : d = (fun S => Classical.propDecidable (P S)) := Subsingleton.elim _ _
  subst d
  rfl

theorem nonneg {p : ℝ} (hp : 0 ≤ p) (one : p ≤ 1) (A S : Finset V) :
    0 ≤ mass p A S := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr one) _)

theorem polynomial (p z : ℝ) (A : Finset V) :
    ∑ S ∈ A.powerset, mass p A S * z^S.card = (p*z+(1-p))^A.card := by
  have h := Finset.prod_add (fun _ : V => p*z) (fun _ => 1-p) A
  simp only [prod_const] at h
  rw [h]
  apply sum_congr rfl
  intro S _
  rw [mass,mul_pow]
  ring

theorem total (p : ℝ) (A : Finset V) :
    ∑ S ∈ A.powerset, mass p A S = 1 := by
  have h := polynomial p 1 A
  simpa [show p+(1-p) = 1 by ring] using h

theorem miss_exact (p : ℝ) {A U : Finset V} (s : U ⊆ A) :
    prob p A (fun S => Disjoint U S) = (1-p)^U.card := by
  have sets : A.powerset.filter (fun S => Disjoint U S) = (A \ U).powerset := by
    ext S
    simp only [mem_filter,mem_powerset,disjoint_left,subset_iff]
    constructor
    · rintro ⟨a,b⟩ x h
      exact mem_sdiff.mpr ⟨a h,fun z => b z h⟩
    · intro h
      exact ⟨fun _ k => (mem_sdiff.mp (h k)).1, fun _ z k => (mem_sdiff.mp (h k)).2 z⟩
  rw [prob_eq p A (fun S => Disjoint U S),sets]
  calc
    _ = ∑ S ∈ (A \ U).powerset, mass p (A \ U) S * (1-p)^U.card := by
      apply sum_congr rfl
      intro S m
      have sub := mem_powerset.mp m
      have eq : (A \ S).card = ((A \ U) \ S).card + U.card := by
        have t := card_le_card sub
        rw [card_sdiff_of_subset s] at t
        have ds := card_sdiff_add_card_eq_card s
        rw [card_sdiff_of_subset (sub.trans sdiff_subset), card_sdiff_of_subset sub,
            card_sdiff_of_subset s]
        omega
      rw [mass,mass,eq,pow_add, mul_assoc]
    _ = _ := by rw [← sum_mul,total,one_mul]

theorem prob_mono {p : ℝ} (hp : 0 ≤ p) (one : p ≤ 1) {A : Finset V}
    {P Q : Finset V → Prop} (sub : ∀ S, P S → Q S) : prob p A P ≤ prob p A Q := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro S m
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,sub S (mem_filter.mp m).2⟩
  · exact fun S _ _ => nonneg hp one A S

theorem union {p : ℝ} (hp : 0 ≤ p) (one : p ≤ 1) (A : Finset V)
    (P Q : Finset V → Prop) :
    prob p A (fun S => P S ∨ Q S) ≤ prob p A P + prob p A Q := by
  rw [prob_eq p A (fun S => P S ∨ Q S),prob_eq p A P,prob_eq p A Q]
  have eq : A.powerset.filter (fun S => P S ∨ Q S) =
      A.powerset.filter P ∪ A.powerset.filter Q := by ext; simp; tauto
  rw [eq, ← sum_union_inter]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun S _ => nonneg hp one A S

theorem union_many {I : Type*} {p y : ℝ} (hp : 0 ≤ p) (one : p ≤ 1)
    (A : Finset V) (F : I → Finset V → Prop) (s : Finset I)
    (h : ∀ i ∈ s, prob p A (F i) ≤ y) :
    prob p A (fun S => ∃ i ∈ s, F i S) ≤ s.card * y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | @insert i s no ih =>
    have eq : (fun S => ∃ j ∈ insert i s, F j S) = (fun S => F i S ∨ ∃ j ∈ s, F j S) := by
      funext S
      simp
    rw [eq,card_insert_of_notMem no,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (union hp one _ _ _).trans (add_le_add (h i (mem_insert_self ..))
      (ih fun j m => h j (mem_insert_of_mem m)))

end
end DynamicSpanners.Bernoulli
