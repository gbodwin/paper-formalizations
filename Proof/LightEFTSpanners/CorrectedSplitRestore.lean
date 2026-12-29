import LightEFTSpanners.CorrectedSplitSafe

/-! Pull a coloring back through the splice. The removed identity
receives the color of the new link, if that link was used. -/
namespace LightEFTSpanners.Pack
open Finset HalfSupport
variable {n k : ℕ} {E : Type*} [DecidableEq E]
  {G : Net (Fin n) E} {D T : Finset E} {z : Fin n} {i j : E} {A : Colors E k}

def expand (i j : E) (T : Finset E) :=
  if i ∈ T then insert j T else T

theorem mem_expand {e : E} : e ∈ expand i j T ↔ e ∈ T ∨ e = j ∧ i ∈ T := by
  by_cases hi : i ∈ T <;> simp [expand,hi,or_comm]

theorem expand_link (hi : i ∈ incident G D z) (hj : j ∈ incident G D z)
    {a b : Fin n} (h : Robust (splice G z i j) T 1 a b) :
    Robust G (expand i j T) 1 a b := by
  intro S hs
  obtain ⟨e,he⟩ := card_pos.mp (h S hs)
  obtain ⟨ht,hc⟩ := mem_filter.mp he
  apply card_pos.mpr
  by_cases heq : e = i
  · subst e
    have hp : Across G i S ∨ Across G j S := by
      rw [incident_cross hi S,incident_cross hj S]
      simp only [Across,splice,Function.update_self,Cross] at hc
      unfold Cross
      tauto
    rcases hp with h'|h'
    · exact ⟨i,mem_filter.mpr ⟨mem_expand.mpr (Or.inl ht),h'⟩⟩
    · exact ⟨j,mem_filter.mpr ⟨mem_expand.mpr (Or.inr ⟨rfl,ht⟩),h'⟩⟩
  · have he' : splice G z i j e = G e := Function.update_of_ne heq _ _
    exact ⟨e,mem_filter.mpr ⟨mem_expand.mpr (Or.inl ht),by
      unfold Across at *
      rwa [he'] at hc⟩⟩

def restore (i j : E) (A : Colors E k) : Colors E k := fun t => expand i j (A t)

theorem restore_spec (hi : i ∈ incident G D z) (hj : j ∈ incident G D z)
    (hs : Safe G D k z i j) (ha : Connects (splice G z i j) (D.erase j) A) :
    Connects G D (restore i j A) := by
  have hne (t : Fin k) : j ∉ A t := fun h => notMem_erase j D (ha.sub t h)
  constructor
  · intro t e he
    rcases mem_expand.mp he with he' | ⟨rfl,_⟩
    · exact mem_of_mem_erase (ha.sub t he')
    · exact (mem_filter.mp hj).1
  · intro a b hab
    apply disjoint_left.mpr
    intro e he hf
    rcases mem_expand.mp he with he'|⟨rfl,ha'⟩
    · rcases mem_expand.mp hf with hf'|⟨rfl,_⟩
      · exact disjoint_left.mp (ha.disj hab) he' hf'
      · exact hne a he'
    · rcases mem_expand.mp hf with hf' | ⟨_,hb'⟩
      · exact hne b hf'
      · exact disjoint_left.mp (ha.disj hab) ha' hb'
  · exact fun a b h t => expand_link hi hj (ha.keep _ _ (hs a b h) t)

end LightEFTSpanners.Pack
