import LightEFTSpanners.CorrectedUncrossingSets

/-! A maximal compatible family suffices to separate every direction.
Use a nonzero tight row with the fewest conflicts and uncross once. -/
namespace LightEFTSpanners.HalfSupport
open Finset
variable {U I : Type*} [Fintype I] {a b : I → U} {F L : Finset (Finset U)}
attribute [local instance] Classical.propDecidable

def Uncross (a b : I → U) (F : Finset (Finset U)) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, ¬ Compatible S T →
    ∃ P ∈ F, ∃ Q ∈ F, Replacement S T P ∧ Replacement S T Q ∧
      ∀ d, row a b d S + row a b d T = row a b d P + row a b d Q

theorem maximal_laminar [DecidableEq U] (F : Finset (Finset U)) :
    ∃ L ⊆ F, Laminar L ∧ ∀ S ∈ F, (∀ T ∈ L, Compatible S T) → S ∈ L := by
  let C := F.powerset.filter Laminar
  have h0 : ∅ ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [Laminar]⟩
  obtain ⟨L,hl,hmax⟩ := exists_max_image C card ⟨∅,h0⟩
  obtain ⟨hsub,hla⟩ := mem_filter.mp hl
  have hh := mem_powerset.mp hsub
  refine ⟨L,hh,hla,?_⟩
  intro S hs h
  by_contra hn
  have hL : Laminar (insert S L) := by
    intro P hp Q hq
    rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
    · exact compatible_self _
    · exact h _ hq'
    · exact (h _ hp').symm
    · exact hla _ hp' _ hq'
  have hlt := hmax (insert S L) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hs hh),hL⟩)
  rw [card_insert_of_notMem hn] at hlt
  omega

theorem separate_laminar (h : Uncross a b F) (hs : Separates a b F)
    (hl : L ⊆ F) (hla : Laminar L)
    (hmax : ∀ S ∈ F, (∀ T ∈ L, Compatible S T) → S ∈ L) :
    Separates a b L := by
  intro d hd
  apply hs d
  intro S hS
  by_contra hn
  let C := F.filter (fun R => row a b d R ≠ 0)
  obtain ⟨A,ha,hmin⟩ := exists_min_image C (fun R => (conflicts L R).card)
    ⟨S,mem_filter.mpr ⟨hS,hn⟩⟩
  obtain ⟨hA,hne⟩ := mem_filter.mp ha
  by_cases hg : ∀ T ∈ L, Compatible A T
  · exact hne (hd A (hmax A hA hg))
  push Not at hg
  obtain ⟨T,ht,hconf⟩ := hg
  obtain ⟨P,hp,Q,hq,hr,hr',heq⟩ := h A hA T (hl ht) hconf
  have hzero (R : Finset U) (hm : R ∈ F) (hr : Replacement A T R) : row a b d R = 0 := by
    by_contra hnon
    exact (Nat.not_le_of_gt (fewer hla ht hconf hr)) (hmin R (mem_filter.mpr ⟨hm,hnon⟩))
  have he := heq d
  rw [hd T ht,hzero P hp hr,hzero Q hq hr',add_zero,add_zero] at he
  exact hne he

theorem half_of_uncross [Nonempty I] [DecidableEq U] {x : I → ℚ}
    (h : Uncross a b F) (hs : Separates a b F)
    (hi : ∀ S ∈ F, Integral (row a b x S)) (hc : ∀ S ∈ F, ∃ i, Cross S (a i) (b i))
    (hx : ∀ i, 0 < x i) : ∃ i, 1 ≤ 2*x i := by
  obtain ⟨L,hl,hla,hm⟩ := maximal_laminar F
  exact laminar_half hla (separate_laminar h hs hl hla hm)
    (fun S hS => hi S (hl hS)) (fun S hS => hc S (hl hS)) hx

end LightEFTSpanners.HalfSupport
