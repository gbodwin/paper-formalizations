import Weak.Exact
import Directed.PolyStrong
namespace Directed.LDD
open Finset Poly Height
variable {E : Type} [Fintype E] [DecidableEq E]
    {A : Finset E → Prop} [Fintype (Subtype A)] {b : E → ℚ} {m : ℕ}

theorem sparse (h : Bound A b) (hb : ∀ e, 0 ≤ b e) (hi : ∀ e, Small m (b e)) :
    ∃ p : Subtype A → ℚ, Mix A b (Subtype A) Subtype.val p ∧
      Compact (radius (Fintype.card E + 3) m) p ∧ (supp p).card ≤ Fintype.card E + 2 := by
  classical
  have u (i : Option (Subtype A)) (j) : UnitEntry (matrix (K:=ℚ) A i j) := by
    rcases j with (_|e)
    · rename_i t; cases t <;> simp [UnitEntry,matrix]
    cases i with
    | none => simp [UnitEntry,matrix]
    | some X => simp only [matrix]; split <;> simp [UnitEntry]
  have r (i : Option (Subtype A)) : Small m (rhs i) := by
    cases i
    · exact one _
    · exact zero _
  have d (j : Col E) : Small m (obj b j) := by
    rcases j with (t|e)
    · cases t
      · exact (one _).neg
      · exact one _
    exact (hi e).neg
  obtain ⟨x,y,t,v,eq,_,c,s⟩ := small_strong (startP A) (startD (A:=A) hb) u r d
  have e : Fintype.card (Col E) = Fintype.card E + 2 := by simp [Col,add_comm]
  rw [e] at c s
  refine ⟨_,recover h t v eq,?_,?_⟩
  · obtain ⟨l,a,k,f⟩ := c
    exact ⟨l,a,k,fun i => f (some i)⟩
  apply le_trans _ s
  apply card_le_card_of_injOn some
  · intro i a
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩
  exact fun _ _ _ _ => Option.some.inj
end Directed.LDD
