import Source.System
noncomputable section
namespace Directed.Source
open Finset Witness
open scoped Classical
variable {I J V : Type} [Fintype I] [DecidableEq V] {h : ℕ}
    {d : J → V → ℝ} {tag : I → J} {q : I → Tile V h}
    {R : V → V → Prop} {ε : ℝ}

def links (q : I → Tile V h) (j : I) : Cells I h :=
  univ.filter fun x => (q j).back x.2 ∈ (q x.1).tails

theorem tally (q : I → Tile V h) (j : I) :
    ((links q j).card:ℝ) =
      ∑ i, ((univ.filter fun k => (q j).back k ∈ (q i).tails).card:ℝ) := by
  unfold links
  simp only [← sum_boole]
  rw [Fintype.sum_prod_type]

theorem base_count [Fintype V] [Nonempty I]
    (g : ∀ i, Good R (d (tag i)) ε (q i)) :
    ∃ j, (Fintype.card I:ℝ)*h^2 ≤ (Fintype.card V:ℝ)*(links q j).card := by
  obtain ⟨j,_,p⟩ := exists_max_image univ (fun i => (links q i).card) univ_nonempty
  refine ⟨j,overlap q (fun i => d (tag i)) g _ (by positivity) ?_⟩
  intro i
  rw [← tally]
  exact Nat.cast_le.mpr (p i (mem_univ _))

theorem legal_base (g : ∀ i, Good R (d (tag i)) ε (q i))
    (dis : ∀ i j, tag i = tag j → ∀ u ∈ (q i).used, u ∈ (q j).used → i=j)
    (j : I) : distinct tag (links q j) := by
  rintro ⟨i,x⟩ hi ⟨a,y⟩ ha e k
  change x=y at k
  subst y
  exact Prod.ext (dis _ _ e _ ((g i).tail_mem (mem_filter.mp hi).2)
    ((g a).tail_mem (mem_filter.mp ha).2)) rfl

theorem occupied (hh : 0<h) (q : I → Tile V h) (j : I) : (links q j).Nonempty :=
  ⟨(j,⟨0,hh⟩),mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_univ _)⟩⟩
end Directed.Source
