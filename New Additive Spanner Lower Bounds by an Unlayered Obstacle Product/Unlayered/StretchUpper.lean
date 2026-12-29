import Unlayered.Clusters
namespace Unlayered.Stretch
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {x y : V} {E : Finset (Sym2 V)} {k : ℕ}

theorem peel (G : SimpleGraph V) (U : Finset V) (h : U.card < 2^k) :
    ∃ E : Finset (Sym2 V), E.card ≤ 2*U.card ∧ (∀ e ∈ E, e ∈ G.edgeSet) ∧
      ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → Near G E x y (2*k) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h₀|⟨x,hx⟩
    · subst U;exact ⟨∅,by simp⟩
    obtain ⟨j,hj,hs⟩ := small hx G h
    obtain ⟨E,hE,hg,hh⟩ := tree hx G (j+1)
    let S := ball G U x j
    let T := U \ S
    have hst : T ⊂ U := ⟨sdiff_subset,fun he =>
      (mem_sdiff.mp (he hx)).2 (center hx G j)⟩
    obtain ⟨F,hF,hg',hh'⟩ := ih T hst ((card_lt_card hst).trans h)
    refine ⟨E ∪ F,?_,fun e he => (mem_union.mp he).elim (hg e) (hg' e),?_⟩
    · have he : E.card ≤ 2*S.card := hE.trans hs
      have ht : T.card + S.card = U.card := card_sdiff_add_card_eq_card (subset hx G j)
      exact (card_union_le ..).trans (by omega)
    have aux {u v : V} (hu : u ∈ S) (hv : v ∈ U) (he : G.Adj u v) :
        Near G (E ∪ F) u v (2*k) := by
      have hv' : v ∈ ball G U x (j+1) := mem_filter.mpr ⟨hv,.inr ⟨u,hu,he⟩⟩
      exact ((hh u (nested hx G j hu)).symm.add (hh v hv')).mono subset_union_left (by omega)
    intro u hu v hv he
    by_cases h₁ : u ∈ S
    · exact aux h₁ hv he
    by_cases h₂ : v ∈ S
    · exact (aux h₂ hu he.symm).symm
    exact (hh' u (mem_sdiff.mpr ⟨hu,h₁⟩) v (mem_sdiff.mpr ⟨hv,h₂⟩) he).mono
      subset_union_right le_rfl

theorem along (h : ∀ x y, G.Adj x y → Near G E x y k)
    (p : G.Walk x y) : Near G E x y (k*p.length) := by
  induction p with
  | nil => exact Near.refl
  | cons e p ih =>
    rw [Walk.length_cons,mul_add,mul_one,add_comm]
    exact (h _ _ e).add ih

theorem upper {n : ℕ} (G : Graph n) :
    ∃ H : Graph n, (edges H).card ≤ 2*n ∧ Multiplicative G H (2*(n.log2+1)) := by
  obtain ⟨E,hE,hg,hh⟩ := peel (k := n.log2+1) G univ (by simpa using (Nat.lt_log2_self (n := n)))
  let H := fromEdgeSet (E : Set (Sym2 (Fin n)))
  have he : H.edgeSet = (E : Set (Sym2 (Fin n))) := by
    unfold H
    rw [edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm (fun _ h => h.1)
      (fun e hm => ⟨hm,G.edgeSet_subset_compl_diagSet (hg e hm)⟩)
  have ht : edges H = E := by
    ext e;rw [in_edges,he];rfl
  have hH : H ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    rw [he]
    exact fun e hm => hg e hm
  refine ⟨H,by rw [ht];simpa using hE,hH,?_⟩
  intro s t hr
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_edist
  obtain ⟨q,hq,hf⟩ := along (fun x y => hh x (mem_univ _) y (mem_univ _)) p
  have hv : ∀ e ∈ q.edges, e ∈ H.edgeSet := by rw [he];exact hf
  have h := (q.transfer H hv).edist_le
  rw [Walk.length_transfer] at h
  rw [← hp,← Nat.cast_mul]
  exact h.trans (ENat.natCast_le_natCast.mpr hq)
end Unlayered.Stretch
