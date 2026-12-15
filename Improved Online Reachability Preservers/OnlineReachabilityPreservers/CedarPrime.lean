import OnlineReachabilityPreservers.CedarFrame

/-! For a cubic extension of a prime field the coordinate space has size q to the seventh. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {K : Type*} [Field K] [Fintype K] {q : ℕ} [Fact q.Prime] [CharP K q]

theorem prime_cycle (size : Fintype.card K = q^3) : Period (frobenius K q) := by
  intro x
  simp only [frobenius_def,← pow_mul]
  rw [show q*q*q = q^3 by ring,← size,FiniteField.pow_card]

open Polynomial in
theorem prime_size (K : Type*) [Field K] [Fintype K] (q : ℕ) [Fact q.Prime] [CharP K q] :
    Fintype.card (Fixed (frobenius K q)) = q := by
  classical
  have hq := (Fact.out : q.Prime).one_lt
  let S := Fixed (frobenius K q)
  have down : q ≤ Fintype.card S := by
    rw [Fintype.card_eq_nat_card,← Subfield.card_bot K q]
    exact Nat.card_le_card_of_injective (Subfield.inclusion (bot_le : (⊥ : Subfield K) ≤ S))
      (fun _ _ eq => Subtype.ext (congrArg (fun x : S => x.val) eq))
  let Z := (univ : Finset S).image (fun x => x.val)
  have sub : Z.val ⊆ (X^q-X : K[X]).roots := by
    intro x hx
    obtain ⟨x,_,rfl⟩ := mem_image.mp (show x ∈ Z from hx)
    refine mem_roots'.mpr ⟨?_,?_⟩
    · intro e
      simpa [hq.ne',hq.ne] using congr_arg (coeff · 1) e
    · simp only [IsRoot,eval_sub,eval_pow,eval_X,sub_eq_zero]
      exact x.property
  have le := card_le_degree_of_subset_roots sub
  rw [show Z.card = Fintype.card S from (card_image_of_injective _
    (show Function.Injective (fun x : S => x.val) from Subtype.val_injective)).trans card_univ] at le
  exact le_antisymm (le.trans ((natDegree_sub_le ..).trans
    (by simp [hq.le]))) down

theorem space_size (size : Fintype.card K = q^3) :
    Fintype.card (Space (frobenius K q)) = q^7 := by
  simp only [Space,Fintype.card_prod,size,prime_size K q]
  ring

end OnlineReachabilityPreservers.Cedar
