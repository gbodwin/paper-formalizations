import Trim
namespace Better.Balls
open Finset Real
universe u
variable {a b : ℝ} {K : ℕ}

abbrev Grid (q n : ℕ) := ULift.{u} (Fin q) ⊕ ULift.{u} (Fin n)

theorem rectangle_lower (q n : ℕ) :
    ∃ P : Finset (Grid.{u} q n × Grid.{u} q n), P.card = q*n ∧
      ∀ H : SimpleGraph (Grid.{u} q n),
      (∀ p ∈ P, H.edist p.1 p.2 ≤ (⊤ : SimpleGraph _).edist p.1 p.2) →
      q*n ≤ H.edgeSet.ncard := by
  classical
  let f : (Fin q × Fin n) → Grid.{u} q n × Grid.{u} q n := fun p =>
    (Sum.inl ⟨p.1⟩,Sum.inr ⟨p.2⟩)
  let g := fun p => s((f p).1,(f p).2)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    simpa [f] using e
  have und : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    simpa [f,g,Sym2.eq_iff] using e
  refine ⟨univ.image f,by rw [card_image_of_injective _ inj];simp,?_⟩
  intro H keep
  have sub : (↑(univ.image g) : Set _) ⊆ H.edgeSet := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have t := keep (f p) (mem_image_of_mem _ hp)
    have neq : (f p).1 ≠ (f p).2 := by simp [f]
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr (show (⊤ : SimpleGraph _).Adj (f p).1 (f p).2 from neq)] at t
    have z : H.edist (f p).1 (f p).2 ≠ 0 := by simp [neq]
    exact SimpleGraph.edist_eq_one_iff_adj.mp (le_antisymm t (Order.one_le_iff_ne_zero.mpr z))
  simpa only [Set.ncard_coe_finset,card_image_of_injective _ und,card_univ,
    Fintype.card_prod,Fintype.card_fin] using Set.ncard_le_ncard sub

theorem single_rectangle (pres : Single.{u} a b K) (q n : ℕ) :
    (q:ℝ)*n ≤ K*((q:ℝ)+n + ((q:ℝ)+n)^a*((q:ℝ)*n)^b) := by
  obtain ⟨P,sz,force⟩ := rectangle_lower.{u} q n
  obtain ⟨H,_,hp,cost⟩ := pres ⊤ P
  have low : (↑(q*n):ℝ) ≤ H.edgeSet.ncard := by
    exact_mod_cast force H (fun p h => (hp p h).le)
  simpa only [Grid,Fintype.card_sum,Fintype.card_ulift,Fintype.card_fin,sz,
    Nat.cast_add,Nat.cast_mul] using low.trans cost
end Better.Balls
