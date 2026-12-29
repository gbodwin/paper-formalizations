import GreedyShortcuts.FiniteRankAvoidance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Count ordered tuples of exclusions to bound how long a nested
population can avoid every queried member. -/
namespace GreedyShortcuts.LayerAvoidance

open Finset

variable {U W : Type*}
variable (vertices : Finset W) (rank : W → ℕ) (population : W → Finset U)

theorem exists_half_population_after
    (hpop : ∀ v ∈ vertices, (population v).Nonempty)
    (havoid : CanAvoid vertices rank population) {v : W} (hv : v ∈ vertices)
    {q : ℕ} (hq : q ≤ rank v) (hVertices : vertices.card < 2^q) :
    ∃ w ∈ vertices, rank w + q = rank v ∧
      population w ⊆ population v ∧ 2*(population w).card ≤ (population v).card := by
  classical
  let ends := vertices.filter (fun w => rank w+q = rank v ∧ population w ⊆ population v)
  let tuples (s : Finset U) := Fintype.piFinset (fun _ : Fin q => s)
  let omitted (w : W) := tuples (population v \ population w)
  have hSize : q ≤ (population v).card :=
    hq.trans ((Nat.le_succ _).trans (population_card_lower vertices rank population hpop havoid hv))
  have hCover : tuples (population v) ⊆ ends.biUnion omitted := by
    intro f hf
    have himage : Finset.univ.image f ⊆ population v := by
      intro u hu
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact Fintype.mem_piFinset.mp hf i
    obtain ⟨S,hImage,hS,hCard⟩ := Finset.exists_subsuperset_card_eq himage
      (Finset.card_image_le.trans_eq (by simp)) hSize
    obtain ⟨w,hw,hr,hSub,hDisjoint⟩ := avoid_finset vertices rank population hpop havoid S hv
      (hCard.symm ▸ hq)
    refine Finset.mem_biUnion.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,hCard ▸ hr,hSub⟩,?_⟩
    refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hf i,?_⟩)
    exact fun hi => Finset.disjoint_left.mp hDisjoint hi (hImage (Finset.mem_image_of_mem _ (by simp)))
  by_contra! hNo
  have hEach (w : W) (hw : w ∈ ends) :
      2^q*(omitted w).card ≤ (population v).card^q := by
    obtain ⟨hwv,hr,hSub⟩ := Finset.mem_filter.mp hw
    have hBig := hNo w hwv hr hSub
    have hLe := Finset.card_le_card hSub
    change 2^q*(tuples (population v \ population w)).card ≤ _
    rw [Fintype.card_piFinset_const,← mul_pow,Finset.card_sdiff_of_subset hSub]
    exact Nat.pow_le_pow_left (by omega) q
  have hCount : 2^q*(population v).card^q ≤ ends.card*(population v).card^q := calc
    _ = 2^q*(tuples (population v)).card := by rw [Fintype.card_piFinset_const]
    _ ≤ 2^q*(ends.biUnion omitted).card := Nat.mul_le_mul_left _ (Finset.card_le_card hCover)
    _ ≤ 2^q*∑ w ∈ ends, (omitted w).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ w ∈ ends, 2^q*(omitted w).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _w ∈ ends, (population v).card^q := Finset.sum_le_sum hEach
    _ = _ := by simp
  exact (not_le_of_gt hVertices) ((Nat.le_of_mul_le_mul_right hCount
    (Nat.pow_pos (Finset.card_pos.mpr (hpop v hv)))).trans
    (Finset.card_le_card (Finset.filter_subset _ _)))

/-- Each block of `q` ranks can halve the population. A nonempty
population cannot descend through `q²` ranks under the two size caps. -/
theorem rank_lt_square_of_small_populations
    (hpop : ∀ v ∈ vertices, (population v).Nonempty)
    (havoid : CanAvoid vertices rank population) {v : W} (hv : v ∈ vertices)
    {q : ℕ} (hVertices : vertices.card < 2^q) (hPopulation : (population v).card < 2^q) :
    rank v < q^2 := by
  by_contra! hRank
  have hDescend (j : ℕ) (hj : j ≤ q) : ∃ w ∈ vertices,
      rank w+j*q = rank v ∧ 2^j*(population w).card ≤ (population v).card := by
    induction j with
    | zero => exact ⟨v,hv,by simp⟩
    | succ j ih =>
      obtain ⟨u,hu,hru,hPop⟩ := ih (by omega)
      have hNext : q ≤ rank u := by
        have hTotal := (Nat.mul_le_mul_right q hj).trans (by simpa only [pow_two] using hRank)
        rw [Nat.add_mul,Nat.one_mul] at hTotal
        omega
      obtain ⟨w,hw,hrw,_,hHalf⟩ :=
        exists_half_population_after vertices rank population hpop havoid hu hNext hVertices
      refine ⟨w,hw,?_,?_⟩
      · rw [Nat.add_mul,Nat.one_mul]
        omega
      · rw [pow_succ,mul_assoc]
        exact (Nat.mul_le_mul_left _ hHalf).trans hPop
  obtain ⟨w,hw,_,hSmall⟩ := hDescend q le_rfl
  exact (not_le_of_gt hPopulation) ((Nat.le_mul_of_pos_right _
    (Finset.card_pos.mpr (hpop w hw))).trans hSmall)

end GreedyShortcuts.LayerAvoidance
