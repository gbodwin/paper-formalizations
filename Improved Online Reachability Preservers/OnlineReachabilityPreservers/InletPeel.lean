import OnlineReachabilityPreservers.MixedBlockPacking

/-! Peel mixed incidences on the original grid, without moving any block boundary. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Inlet
open Finset MixedBlock
variable {n p L h : ℕ} {rows : Fin p → List (Fin n)}

abbrev Slot (n p : ℕ) := Fin p × Fin n

def Avoids (v : Slot n p) (R : Finset (Fin p)) (X : Finset (Fin n))
    (e : Finset (Slot n p)) : Prop :=
  ∀ w ∈ e, (w.1 = v.1 ∨ w.1 ∉ R) ∧ (w.2 = v.2 ∨ w.2 ∉ X)

def Rich (rows : Fin p → List (Fin n)) (L h : ℕ) (T : Finset (Slot n p)) (v : Slot n p) : Prop :=
  ∀ R : Finset (Fin p), ∀ X : Finset (Fin n), R.card ≤ h → X.card ≤ h →
    ∃ e, Pattern rows L e ∧ e ⊆ T ∧ v ∈ e ∧ Avoids v R X e

structure Cover (rows : Fin p → List (Fin n)) (L h : ℕ) (S : Finset (Slot n p))
    (A : Slot n p → Finset (Fin p)) (B : Slot n p → Finset (Fin n)) : Prop where
  small : ∀ v, (A v).card ≤ h ∧ (B v).card ≤ h
  hit : ∀ e, Pattern rows L e → e ⊆ S → ∃ v ∈ e, ¬ Avoids v (A v) (B v) e

/-- On the complement of the surviving core even the first incidence removed
from a triangle can block it. The budgets are per incidence. -/
theorem peel (rows : Fin p → List (Fin n)) (L h : ℕ) (T : Finset (Slot n p)) :
    ∃ U ⊆ T, (∀ v ∈ U, Rich rows L h U v) ∧ ∃ A B, Cover rows L h (T \ U) A B := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases all : ∀ v ∈ T, Rich rows L h T v
    · refine ⟨T,Subset.rfl,all,fun _ => ∅,fun _ => ∅,fun _ => by simp,?_⟩
      intro e pat sub
      have := card_le_card sub
      simp [pat.size] at this
    push Not at all
    obtain ⟨v,on,bad⟩ := all
    unfold Rich at bad
    push Not at bad
    obtain ⟨R,X,pr,px,deny⟩ := bad
    obtain ⟨U,sub,core,A,B,c⟩ := ih (T.erase v) (erase_ssubset on)
    refine ⟨U,sub.trans (erase_subset ..),core,Function.update A v R,Function.update B v X,?_,?_⟩
    · intro w
      by_cases eq : w = v
      · subst w; simpa using And.intro pr px
      simpa [eq] using c.small w
    intro e pat inside
    by_cases mem : v ∈ e
    · refine ⟨v,mem,?_⟩
      simp only [Function.update_self]
      exact deny e pat (inside.trans sdiff_subset) mem
    have rest : e ⊆ T.erase v \ U := by
      intro w hw
      obtain ⟨inT,out⟩ := mem_sdiff.mp (inside hw)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by rintro rfl; contradiction,inT⟩,out⟩
    obtain ⟨w,hw,hit⟩ := c.hit e pat rest
    have ne : w ≠ v := by rintro rfl; contradiction
    exact ⟨w,hw,by simpa [ne] using hit⟩

end OnlineReachabilityPreservers.Inlet
