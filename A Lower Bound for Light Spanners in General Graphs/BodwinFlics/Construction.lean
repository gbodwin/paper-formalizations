import BodwinFlics.EventBounds
import BodwinFlics.FixedProjection
import BodwinFlics.Survival

/-! §2.4, fixed k. Every actual deletion is covered by the event for a
counted source cycle. A single assignment retains half of the chords. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners Finset
attribute [local instance] Classical.propDecidable

variable {n N k s d : ℕ} (F : SimpleGraph (Fin n)) (h : 4*(k*s)*n ≤ N)

noncomputable def lost (F : SimpleGraph (Fin n)) (h : 4*(k*s)*n ≤ N) (e : Sym2 (Fin n)) : Finset (Experiment n k s) :=
  univ.filter (fun ω => Threatened (chordsOf h ω F) s (threshold k s) (liftEdge h ω e))

theorem deletion_bound (hk : 2 ≤ k) (hs : 2*k < s) (hg : HighGirth F (2*k-1))
    (hd : ∀ i, F.degree i ≤ d)
    (hcut : 4 * (d*n) * 8^(2*k) ≤ (2*k).factorial * s^(2*k))
    (e : Sym2 (Fin n)) (he : e ∈ F.edgeFinset) :
    4 * (lost F h e).card ≤ Fintype.card (Experiment n k s) := by
  revert he
  refine Sym2.inductionOn e ?_
  intro u v he
  have hadj : F.Adj u v := (mem_edgeSet F).mp (mem_edgeFinset.mp he)
  have hsub : lost F h s(u,v) ⊆ cycleEvents k 0 s hadj := by
    intro ω hω
    obtain ⟨q,hq,hstep⟩ := fixed_projection hk hs hg h ω hadj (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨⟨q,hq⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,by simpa using hstep⟩⟩
  have hb := cycleEvents_bound (c := 0) (s := s) hk (by omega) hg hd hadj (by simpa using hcut)
  exact (Nat.mul_le_mul_left 4 (card_le_card hsub)).trans hb

theorem retains_half (hk : 2 ≤ k) (hs : 2*k < s) (hg : HighGirth F (2*k-1))
    (hd : ∀ i, F.degree i ≤ d)
    (hcut : 4 * (d*n) * 8^(2*k) ≤ (2*k).factorial * s^(2*k)) :
    ∃ ω : Experiment n k s,
      F.edgeFinset.card ≤ 2 * (retain (chordsOf h ω F) s (threshold k s)).card := by
  let inst : NeZero (k*s) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let E := ↥F.edgeFinset
  let bad : E → Finset (Experiment n k s) := fun e => lost F h e.val
  have hb (e : E) : 2 * (bad e).card ≤ Fintype.card (Experiment n k s) :=
    (Nat.mul_le_mul_right _ (show 2 ≤ 4 by decide)).trans
      (deletion_bound F h hk hs hg hd hcut e.val e.property)
  obtain ⟨ω,hω⟩ := some_good_assignment bad hb
  let K := univ \ deleted bad ω
  have hK : K.card ≤ (retain (chordsOf h ω F) s (threshold k s)).card := by
    apply card_le_card_of_injOn (fun e : E => liftEdge h ω e.val)
    · intro e he
      have hn := (mem_sdiff.mp he).2
      refine mem_retain.mpr ⟨mem_image.mpr ⟨e.val,e.property,rfl⟩,fun hh => hn ?_⟩
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
    · exact ((liftEdge_inj h ω).comp Subtype.val_injective).injOn
  have he : Fintype.card E = F.edgeFinset.card := Fintype.card_coe _
  rw [he] at hω
  unfold K at hK
  rw [card_sdiff_of_subset (subset_univ _),card_univ,he] at hK
  exact ⟨ω,by omega⟩

/-- Finite fixed-k construction before selecting the source and sizes.
The result includes a genuine MST and the weighted girth of the final graph. -/
theorem finite_construction (hk : 2 ≤ k) (hs : 2*k < s) (hg : HighGirth F (2*k-1))
    (hd : ∀ i, F.degree i ≤ d) (hN : 3 ≤ N) (hgN : threshold k s < N)
    (hcut : 4 * (d*n) * 8^(2*k) ≤ (2*k).factorial * s^(2*k))
    (hsize : 4*(k*s)*n ≤ N) :
    ∃ X : Input N, WeightedGirthAbove X.G X.w (threshold k s) ∧
      (F.edgeFinset.card:ℝ)*s ≤ 2*((N:ℝ)-1)*X.ratio X.G := by
  obtain ⟨ω,hω⟩ := retains_half F hsize hk hs hg hd hcut
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hpos : 0 ≤ threshold k s := by unfold threshold; positivity
  rw [← chords_card hsize ω F] at hω
  obtain ⟨X,_,_,hw,hL⟩ := after_deletion hN (valid_chords hsize ω F) hs' hpos hgN
    (Subset.refl _) hω
  rw [chords_card] at hL
  exact ⟨X,hw,hL⟩
end BodwinFlics
