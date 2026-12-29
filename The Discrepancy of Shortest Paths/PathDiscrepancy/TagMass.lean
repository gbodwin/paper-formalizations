import PathDiscrepancy.CenterTrace

/-! Summing over disjoint ordered pairs supplies d² copies of each
interior signed square with the denominator of the full table. -/
namespace PathDiscrepancy.Window
open Finset
universe u v
variable {V : Type u} {I : Type v} [DecidableEq V] {P : Finset I} {S : Finset V}
variable {row : I → Finset V} {l : V → ℕ} {d D : ℕ}

theorem replicate (h : LayeredInput P S row l (4*d) D) {Q : Finset (V × V)}
    (inside : ∀ i ∈ P, tags l d row i ⊆ Q)
    (f : I → ℕ) (g : V × V → ℕ)
    (copy : ∀ i ∈ P, ∀ e ∈ tags l d row i, g e = f i) :
    d^2 * (∑ i ∈ P, f i) ≤ ∑ e ∈ Q, g e := by
  classical
  have dis : Set.PairwiseDisjoint (P : Set I) (tags l d row) :=
    fun _ hi _ hj ne => disjoint_left.mpr fun _ m n => ne (tag_unique h hi hj m n)
  calc
    _ = ∑ i ∈ P, ∑ e ∈ tags l d row i, g e := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have eq : (∑ e ∈ tags l d row i, g e) = ∑ _ ∈ tags l d row i, f i :=
        sum_congr rfl (copy i hi)
      rw [eq]
      simp [tag_count h hi]
    _ = ∑ e ∈ P.biUnion (tags l d row), g e := (sum_biUnion dis).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr inside) (by intros; omega)

def straddles (P : Finset I) (row : I → Finset V) (l : V → ℕ) (d : ℕ)
    (S : Finset V) (table : V × V → Finset V) : Prop :=
  ∀ i ∈ P, ∀ e ∈ tags l d row i, ∀ z ∈ band l d d S, z ∈ table e ↔ z ∈ row i

theorem all_mass {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (ext : RMS.LarsenSpectral.{u,v,_} R)
    (h : LayeredInput P S row l (4*d) D) (k C : ℕ) (size : 4*d ≤ 2^k)
    (many : S.card * (k+1) ≤ P.card) (degree : S.card * D ≤ C*(P.card*(4*d)))
    (pp : 0 < P.card) (pd : 0 < d)
    (table : V × V → Finset V) (cross : straddles P row l d S table) :
    ∃ Y ⊆ S, ∀ c, P.card*d^3 ≤
      4608*(16*(C+2)+2)^2 * RMS.squares (S ×ˢ S) table Y c := by
  obtain ⟨Y,hy,bound⟩ := central_mass ext h k C size many degree pp pd
  refine ⟨Y,hy.trans (filter_subset _ _),fun c => ?_⟩
  have ins : ∀ i ∈ P, tags l d row i ⊆ S ×ˢ S := by
    intro i hi e m
    obtain ⟨x,y⟩ := mem_product.mp m
    exact mem_product.mpr ⟨h.inside i hi (mem_filter.mp x).1,h.inside i hi (mem_filter.mp y).1⟩
  have r : d^2 * RMS.squares P row Y c ≤ RMS.squares (S ×ˢ S) table Y c := by
    apply replicate h ins
    intro i hi e m
    have eq : Y ∩ table e = Y ∩ row i := by
      ext x
      simp only [mem_inter]
      exact and_congr_right fun hx => cross i hi e m x (hy hx)
    rw [linearAnswer_eq,linearAnswer_eq,eq]
  apply le_trans _ (Nat.mul_le_mul_left _ r)
  calc
    _ = d^2 * (P.card*d) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (bound c)).trans_eq (by ring)

end PathDiscrepancy.Window
