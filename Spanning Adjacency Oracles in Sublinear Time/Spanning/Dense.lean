import Spanning.StrongLower
import Spanning.WeakScale

namespace Spanning.Lower
open Finset
variable {n p C k r : ℕ}

/-- A subfamily of approximately regular inputs with D=n, C=8. -/
def DenseBand (I : Input n) := ∀ v, n ≤ 8*I.degree v ∧ I.degree v ≤ n

theorem Frame.dense (F : Frame n (n/4)) (hn : 16 ≤ n) (σ : Labels n) (z : Cell (n/4)) :
    DenseBand (F.test σ z) := by
  intro v
  let I := F.test σ z
  have wit : ∃ f : Fin (n/4) → Vertex n, Function.Injective f ∧
      ∀ i, side F.S (σ.symm v) = side F.S (f i) := by
    by_cases h : σ.symm v ∈ F.S
    · exact ⟨F.A,F.ai,fun i => by simp [side,h,F.am]⟩
    · exact ⟨F.D,F.di,fun i => by simp [side,h,F.dm]⟩
  obtain ⟨f,inj,same⟩ := wit
  have sub : univ.image (σ ∘ f) ⊆ insert v (I.neighbors v).toFinset := by
    intro u h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    by_cases e : v = σ (f i)
    · exact mem_insert.mpr (Or.inl e.symm)
    apply mem_insert.mpr
    right
    rw [List.mem_toFinset,I.exactList]
    have g : key v (σ (f i)) ∈ cliqueGraph (half F.S σ) := by
      rw [clique_key,half_side,half_side,Equiv.symm_apply_apply]
      exact ⟨e,same i⟩
    obtain ⟨a,b⟩ := (mem_filter.mp g).2
    exact mem_filter.mpr ⟨mem_univ _,a,Or.inl b⟩
  have lo := (card_le_card sub).trans (card_insert_le _ _)
  have hi := card_le_univ (I.neighbors v).toFinset
  rw [card_image_of_injective _ (σ.injective.comp inj),card_univ,Fintype.card_fin,
    List.toFinset_card_of_nodup (I.unique v)] at lo
  rw [List.toFinset_card_of_nodup (I.unique v),Fintype.card_fin] at hi
  change n ≤ 8*(I.neighbors v).length ∧ (I.neighbors v).length ≤ n
  omega

end Spanning.Lower
