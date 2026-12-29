import UniqueShortestPaths.Unoriented

/-! Transferring both directions of Theorem 3.12 without quotienting
commodity incidence. The key point is that forgetting orientation cannot
hide a genuinely distinct rival obtained from the doubled system. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*} [Fintype V] [Fintype I] {P : I → Atom V} {W : Weights V}

/-- Equal boundaries and support containment suffice for equality when the
given set is reduced, simple and consistent. No metrizability assumption. -/
theorem equal_of_contained (i₀ : I) (hr : Reduced (tally P)) (hs : ∀ i, (P i).val.Simple)
    (hc : Consistent (paths P)) (hi : Function.Injective P)
    (hw : Reduced W) (he : boundary W = boundary (tally P))
    (hu : ∀ q, 0 < W q → 0 < tally P q) : W = tally P := by
  obtain ⟨B,hb,hb'⟩ := group_system i₀ hr hs hc hi hw (hw.split hr he).2
  have hpoint (i : I) : B i = point (P i) := by
    apply (hb i).point_of_tally hr hs hc
    intro q hq
    apply hu
    rw [← hb', Finset.sum_apply]
    exact sum_pos' (fun j _ => (hb j).nn q) ⟨i,mem_univ i,hq⟩
  rw [← hb',tally]
  exact sum_congr rfl fun i _ => hpoint i

/-- Reduced, unweighted sets of undirected paths. P chooses one orientation
per path. The competing weights may occur on either or both orientations.
Their identity is tested by orbit totals. -/
theorem undirected_3_12 (P : I → Atom V) (hi : DistinctUpToReversal P)
    (hr : UReduced (tally P)) (hk : 2 ≤ Fintype.card I) :
    UndirectedStrong (paths P) ↔
      (∀ i, (paths P i).Simple) ∧ Consistent (both (paths P)) ∧
      ¬ ∃ W, UReduced W ∧ und (boundary W) = und (boundary (tally P)) ∧
        orbit W ≠ orbit (tally P) := by
  have hpair : Reduced (tally (paired P)) := by rw [← orbit_tally]; exact hr.2
  have hbk : 2 ≤ Fintype.card (Bool × I) := by simp; omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have hinj (hs : ∀ j, (paths (paired P) j).Simple) : Function.Injective (paired P) :=
    paired_injective hi (fun i => hpair.distinct_ends hs (false,i))
  rw [corollary_1_15,← paths_paired]
  constructor
  · intro h
    obtain ⟨hs,hc⟩ := strong_regular h
    refine ⟨fun i => hs (false,i),hc,?_⟩
    rintro ⟨W,hw,he,hn⟩
    apply hn
    rw [orbit_tally]
    apply unique_reduced (false,i₀) hpair (hinj hs) h hw.2
    rw [← orbit_tally,orbit_boundary,orbit_boundary,he]
  · rintro ⟨hs,hc,hu⟩
    have hbs : ∀ j, (paths (paired P) j).Simple := by
      rintro ⟨_|_,i⟩
      · exact hs i
      · exact (Path.simple_reverse _).mpr (hs i)
    apply (theorem_3_12 (paired P) (hinj hbs) hpair hbk).mpr
    refine ⟨hbs,hc,?_⟩
    rintro ⟨B,hb,he,hne⟩
    obtain ⟨hw,hd⟩ := averaged_reduced hr.2 hb (by rwa [orbit_tally])
    apply hu
    refine ⟨_,hw,hd,fun heq => hne ?_⟩
    apply equal_of_contained (false,i₀) hpair hbs hc (hinj hbs) hb he
    intro q hq
    rw [← orbit_tally,← heq,orbit_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ) < 2⁻¹) hq) (hw.1 _)

omit [Fintype I] in
/-- The prescribed orientation of any individual path can be reversed
independently without changing the meaning of undirected metrizability. -/
theorem orient_independent (P Q : I → Path V)
    (h : ∀ i, Q i = P i ∨ Q i = (P i).reverse) :
    UndirectedStrong P ↔ UndirectedStrong Q := by
  have transport (A B : I → Path V) (hh : ∀ i, B i = A i ∨ B i = (A i).reverse)
      (ha : UndirectedStrong A) : UndirectedStrong B := by
    obtain ⟨E,w,he,hw,hA⟩ := ha
    refine ⟨E,w,he,hw,fun i => ?_⟩
    change (B i).Optimal E w
    rcases hh i with eq|eq
    · rw [eq]; exact hA i
    rw [eq]; exact Path.Optimal.reverse he hw (hA i)
  refine ⟨transport P Q h,transport Q P fun i => ?_⟩
  rcases h i with he|he
  · exact .inl he.symm
  exact .inr (by rw [he,Path.reverse_reverse])

end UniqueShortestPaths
