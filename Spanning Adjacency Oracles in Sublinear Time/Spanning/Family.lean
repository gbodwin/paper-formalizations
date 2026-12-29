import Spanning.ScaleSize

namespace Spanning.Multi
open Finset Color
variable {I : Type} [Fintype I] [DecidableEq I]
  {n δ r j : ℕ} {G : Graph (Vertex n)} {m : Mode} {ell : I → ℕ} {u : I → Choices n}

def productSpace (G : Graph (Vertex n)) (ell : I → ℕ) (r j : ℕ) :=
  Fintype.piFinset fun i => space G (ell i) r j

theorem product_live (G : Graph (Vertex n)) (pos : ∀ i, 0 < ell i) (r j : ℕ) :
    (productSpace G ell r j).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun i => space_live G (pos i) r j

noncomputable def excludedRuns (G : Graph (Vertex n)) (m : Mode) (ell : I → ℕ) (r j : ℕ) :=
  univ.biUnion (slice (fun i => space G (ell i) r j) (fun i => bad G m (ell i) r j))

theorem family_tail (G : Graph (Vertex n)) (m : Mode)
    (pos : ∀ i, 0 < ell i) (jp : 0 < j) (r : ℕ) :
    2^j * (excludedRuns G m ell r j).card ≤
      Fintype.card I * ((n+1+n^2)*(productSpace G ell r j).card) :=
  simultaneous _ _ fun i => scale_bound G m (pos i) jp r

theorem outside (leg : u ∈ productSpace G ell r j) (ok : u ∉ excludedRuns G m ell r j)
    (i : I) : u i ∉ bad G m (ell i) r j := by
  intro b
  apply ok
  refine mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro t
  by_cases eq : t = i
  · subst t
    rw [ite_eq_left rfl]
    exact b
  · rw [ite_eq_right eq]
    exact Fintype.mem_piFinset.mp leg t

noncomputable def output (G : Graph (Vertex n)) (m : Mode) (ell : I → ℕ)
    (δ r j : ℕ) (u : I → Choices n) :=
  Table.unionGraph (fun i => bucket G m (ell i) r j (u i)) (deg G) ell δ

theorem all_paths (cover : Covers G ell δ) (leg : u ∈ productSpace G ell r j)
    (ok : u ∉ excludedRuns G m ell r j) :
    Spanner G (output G m ell δ r j u) m.stretch :=
  Table.stretch _ _ _ _ cover fun i v big =>
    ready (Fintype.mem_piFinset.mp leg i) (outside leg ok i) v big

end Spanning.Multi
