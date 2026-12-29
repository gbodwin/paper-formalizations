import Unlayered.Cover
import Unlayered.Pairwise

namespace Unlayered
open SimpleGraph Finset Preserver
open scoped Classical

theorem in_edges {V : Type} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    e ∈ edges G ↔ e ∈ G.edgeSet := by rw [edges,mem_edgeFinset]

/-- A constructive counting argument for the upper half of Theorem 3.
No consistency of independently chosen geodesics is assumed. -/
theorem preserver {V : Type} [Fintype V] (G : SimpleGraph V) (P : Finset (V × V)) :
    ∃ H : SimpleGraph V, (edges H).card ≤ Fintype.card V + P.card^2 ∧
      PairwiseAdditive G H P 0 := by
  obtain ⟨R⟩ := construct G P
  let H := fromEdgeSet (R.E : Set (Sym2 V))
  have hE : H.edgeSet = (R.E : Set (Sym2 V)) := by
    unfold H
    rw [edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm (fun _ h => h.1) (fun e he =>
      ⟨he,G.edgeSet_subset_compl_diagSet (R.valid e he)⟩)
  have he : edges H = R.E := by
    ext e
    rw [in_edges,hE]
    rfl
  have hH : H ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    rw [hE]
    exact fun e he => R.valid e he
  refine ⟨H,by rw [he]; exact R.size.trans (Nat.add_le_add_right (card_le_univ _) _),hH,?_⟩
  intro a ha
  rw [Nat.cast_zero,add_zero]
  by_cases hr : G.Reachable a.1 a.2
  · obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_edist
    obtain ⟨q,hq,hc⟩ := R.kept a ha p
    have hs : ∀ e ∈ q.edges, e ∈ H.edgeSet := by rw [hE]; exact free.mp hc
    have h := (q.transfer H hs).edist_le
    rw [Walk.length_transfer] at h
    exact h.trans ((ENat.natCast_le_natCast.mpr hq).trans_eq hp)
  · rw [edist_eq_top_of_not_reachable hr]; exact le_top

def Theorem3Upper : Prop :=
  ∀ B : ℕ, ∀ n : ℕ, ∀ (G : Graph n) (P : Finset (Fin n × Fin n)), P.card^2 ≤ B*n →
    ∃ H : Graph n, (edges H).card ≤ (B+1)*n ∧ PairwiseAdditive G H P 0

def Theorem3Lower : Prop :=
  ∀ p : ℕ → ℕ, SuperRoot p → (∀ n, p n ≤ n*n) →
    ∀ b N : ℕ, ∃ n ≥ N, ∃ (G : Graph n) (P : Finset (Fin n × Fin n)), P.card = p n ∧
      ∀ H : Graph n, (edges H).card ≤ b*n → ¬ PairwiseAdditive G H P 0

theorem theorem3 : Theorem3Upper ∧ Theorem3Lower := by
  refine ⟨?_,theorem4 0⟩
  intro B n G P h
  obtain ⟨H,he,hh⟩ := preserver G P
  rw [Fintype.card_fin] at he
  exact ⟨H,he.trans (by rw [add_mul,one_mul];omega),hh⟩

end Unlayered
