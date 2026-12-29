import BodwinFlics.Spanning

/-! §2.2, last construction bullet. The graph inspected for deletion is
the expanded graph H′. Every short cycle that contains a chord has maximum
weight s, so the test can be made without division. -/
namespace BodwinFlics
open SimpleGraph LightSpanners Finset
variable {N : ℕ} {S K : Finset (Sym2 (Fin N))} {s g : ℝ}

def Threatened (S : Finset (Sym2 (Fin N))) (s g : ℝ) (e : Sym2 (Fin N)) : Prop :=
  ∃ (a : Fin N) (p : (assembly S).Walk a a), p.IsCycle ∧ e ∈ p.edges ∧
    walkWeight (weights S s) p ≤ g*s

noncomputable def retain (S : Finset (Sym2 (Fin N))) (s g : ℝ) := by
  classical
  exact S.filter (fun e => ¬ Threatened S s g e)

theorem mem_retain {e : Sym2 (Fin N)} :
    e ∈ retain S s g ↔ e ∈ S ∧ ¬ Threatened S s g e := by
  classical
  exact mem_filter

theorem retain_subset : retain S s g ⊆ S := fun _ h => (mem_retain.mp h).1

theorem sc_or_chord {e : Sym2 (Fin N)} (he : e ∈ (assembly S).edgeSet) :
    e ∈ (cycleGraph N).edgeSet ∨ e ∈ S := by
  rw [assembly,edgeSet_sup] at he
  exact Or.imp_right (fun h => ((mem_edgeGraph _ _).mp h).1) he

theorem chords_mono (hc : Chords S) (h : K ⊆ S) : Chords K := fun e he => hc e (h he)

theorem no_chord_long (hN : 3 ≤ N) (hc : Chords K) {a : Fin N}
    (p : (assembly K).Walk a a) (hp : p.IsCycle) (h : ∀ e ∈ p.edges, e ∉ K) (s : ℝ) :
    (N:ℝ) ≤ walkWeight (weights K s) p := by
  have hin : ∀ e ∈ p.edges, e ∈ (cycleGraph N).edgeSet := by
    intro e he
    exact (sc_or_chord (p.edges_subset_edgeSet he)).resolve_right (h e he)
  have hlen := spanning_length hN (p.transfer _ hin) (hp.transfer hin)
  rw [Walk.length_transfer] at hlen
  rw [walkWeight_eq_length_of_unit _ _ (fun e he => sc_weight hc _ (hin e he))]
  exact_mod_cast hlen

theorem pruned_girth (hN : 3 ≤ N) (hc : Chords S) (hs : 1 ≤ s)
    (hg : 0 ≤ g) (hgN : g < (N:ℝ)) (hK : K ⊆ retain S s g) :
    WeightedGirthAbove (assembly K) (weights K s) g := by
  have hsub := hK.trans retain_subset
  have hmap : assembly K ≤ assembly S := sup_le_sup_left (edgeGraph_mono hsub) _
  intro a p hp e he
  by_cases h : ∃ f ∈ p.edges, f ∈ K
  · obtain ⟨f,hf,hmem⟩ := h
    have hle : weights K s e ≤ s := by
      unfold weights
      split <;> first | exact hs | exact le_rfl
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hg)
    by_contra! hsmall
    apply (mem_retain.mp (hK hmem)).2
    refine ⟨a,p.mapLe hmap,hp.mapLe hmap,by simpa using hf,?_⟩
    rw [walkWeight_mapLe]
    refine (walkWeight_mono p ?_).trans hsmall
    intro x hx
    rcases sc_or_chord (p.edges_subset_edgeSet hx) with hsc|hch
    · rw [sc_weight hc _ hsc, sc_weight (chords_mono hc hsub) _ hsc]
    · simp [weights,hch,hsub hch]
  · push Not at h
    have hw : weights K s e = 1 := by simp [weights,h e he]
    rw [hw, mul_one]
    exact hgN.trans_le (no_chord_long hN (chords_mono hc hsub) p hp h s)

/-- The surviving chords may be any subset of the unthreatened ones.
The input graph of the spanner problem has the full N-vertex unit cycle. -/
theorem after_deletion (hN : 3 ≤ N) (hc : Chords S) (hs : 1 ≤ s)
    (hg : 0 ≤ g) (hgN : g < (N:ℝ)) (hK : K ⊆ retain S s g)
    (hkeep : S.card ≤ 2 * K.card) :
    ∃ X : Input N, X.G = assembly K ∧ X.w = weights K s ∧
      WeightedGirthAbove X.G X.w g ∧
      (S.card:ℝ)*s ≤ 2*((N:ℝ)-1)*X.ratio X.G := by
  obtain ⟨X,hG,hw,_,hl⟩ := lemma11 hN (chords_mono hc (hK.trans retain_subset)) hs
    (by norm_num : (0:ℝ) ≤ 2) (show (S.card:ℝ) ≤ 2*K.card by exact_mod_cast hkeep)
  refine ⟨X,hG,hw,?_,hl⟩
  rw [hG, hw]
  exact pruned_girth hN hc hs hg hgN hK

end BodwinFlics
