import OnlineReachabilityPreservers.ReefIncidence

/-! A potential for deletion. Each difference of colors must separately
exclude full bridges. The best such subset has at most q times the full maximum. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Reef
open Finset Corner Quill
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B d : ℕ} {rows : Family n p} {S T : Finset (Point n p)}
  {e : Point n p} {f : Palette n p q} {b : Bridge (Before rows) d}


def Safe (rows : Family n p) (k : ℕ) (f : Palette n p q) (T : Finset (Point n p)) :=
  ∀ (c : Fin q) (d : ℕ), d + 2 ≤ k → ∀ b : Bridge (Before rows) d,
    ¬ InSet (T.filter fun x => f.1 x.1 - f.2 x.2 = c) b

noncomputable def capacity (rows : Family n p) (k : ℕ) (S : Finset (Point n p))
    (f : Palette n p q) :=
  ((S.powerset.filter fun T => Safe rows k f T).image card).max' (by
    refine ⟨_,mem_image.mpr ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩,rfl⟩⟩
    intro c d lim b on
    simpa using on.1)

theorem best (rows : Family n p) (k : ℕ) (S : Finset (Point n p))
    (f : Palette n p q) :
    ∃ T ⊆ S, Safe rows k f T ∧ T.card = capacity rows k S f := by
  have h : capacity rows k S f ∈ (S.powerset.filter fun T => Safe rows k f T).image card := by
    unfold capacity
    exact max'_mem ..
  obtain ⟨T,ht,eq⟩ := mem_image.mp h
  obtain ⟨sub,safe⟩ := mem_filter.mp ht
  exact ⟨T,mem_powerset.mp sub,safe,eq⟩

theorem pay (sub : T ⊆ S) (ok : Safe rows k f T) : T.card ≤ capacity rows k S f := by
  unfold capacity
  apply le_max'
  exact mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr sub,ok⟩,rfl⟩

theorem ceiling (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (sub : S ⊆ pieceIncidences rows univ) (f : Palette n p q) :
    capacity rows k S f ≤ q * B := by
  obtain ⟨T,part,ok,eq⟩ := best rows k S f
  let h (x : Point n p) := f.1 x.1 - f.2 x.2
  have small (c : Fin q) (_ : c ∈ univ) : (T.filter fun x => h x = c).card ≤ B := by
    by_contra! many
    obtain ⟨d,lim,b,on⟩ := Corner.find ss full ((filter_subset _ _).trans (part.trans sub)) many
    exact ok c d lim b on
  rw [← eq,card_eq_sum_card_fiberwise (f := h) (t := univ) (fun _ _ => mem_univ _)]
  exact (sum_le_sum small).trans_eq (by simp)

end OnlineReachabilityPreservers.Comparison.Reef
