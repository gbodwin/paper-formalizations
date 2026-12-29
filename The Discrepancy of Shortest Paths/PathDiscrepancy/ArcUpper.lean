import PathDiscrepancy.Normalized
import PathDiscrepancy.Upper

/-! Directed vertex and arc incidence, with every ordered pair in the
denominator even when several pairs induce the same restricted row. -/
namespace PathDiscrepancy.RMS
open Finset PathDiscrepancy.Directed
universe u
variable {X I : Type*} [DecidableEq X] {U : Finset X} {B : ℕ}

def Upper (P : Finset I) (U : Finset X) (row : I → Finset X) (B : ℕ) :=
  ∀ Y ⊆ U, ∃ c : X → Bool, (squares P row Y c)^2 ≤ P.card^2*B

theorem upper_fourth (P : Finset I) (T : I → List X)
    (mx : herdiscFourthLE U (P.image T) B) :
    Upper P U (fun i => (T i).toFinset) B := by
  intro Y sub
  obtain ⟨c,good⟩ := mx Y sub
  let f := fun i => (linearAnswer Y (T i).toFinset c).natAbs^2
  have one (i : I) (hi : i ∈ P) : f i ^ 2 ≤ B := by
    have h := good _ (mem_image_of_mem T hi)
    unfold f
    rw [← pow_mul]
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_pow,Int.natCast_natAbs] using h
  have cs : (∑ i ∈ P, f i)^2 ≤ P.card * ∑ i ∈ P, f i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℕ)) f
  refine ⟨c,cs.trans ?_⟩
  rw [pow_two,mul_assoc]
  apply Nat.mul_le_mul_left
  exact (sum_le_sum one).trans_eq (by simp)

theorem directed_upper {V : Type u} [Fintype V] [DecidableEq V]
    {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {K : ℕ} (external : MatousekTwo.{u} K)
    (E : Finset (Arc V)) (w : Arc V → R) (π : V → V → List (Arc V))
    (all : ∀ x y, UniqueShortest E w x (π x y) y) :
    Upper univ univ (fun e : V × V => (vertices (π e.1 e.2) e.2).toFinset)
      (K*Fintype.card V) ∧
    Upper univ E (fun e : V × V => (π e.1 e.2).toFinset) (K*E.card) := by
  obtain ⟨v,e⟩ := directed_one_six external E w π all
  exact ⟨upper_fourth univ (fun e : V × V => vertices (π e.1 e.2) e.2) v,
    upper_fourth univ (fun e : V × V => π e.1 e.2) e⟩

end PathDiscrepancy.RMS
