import LightEFTSpanners.CorrectedPackingPrune

/-! Translate the cut and independence tests on unordered simple keys
to the exact library reachability and acyclicity predicates. -/
namespace LightEFTSpanners.Pack
open Finset HalfSupport SimpleGraph ConnectivityCuts Raw Raw.Binary LightSpanners
variable {n : ℕ} {D : Finset (Key n)} {a b : Fin n}
attribute [local instance] Classical.propDecidable

theorem across_key (e : Key n) (S : Finset (Fin n)) :
    Across ends e S ↔ Crosses (↑S) e := by
  have h := crosses_pair (↑S) (ends e).1 (ends e).2
  rw [ends_key] at h
  exact h.symm

theorem across_pair (a b : Fin n) (S : Finset (Fin n)) :
    Across ends s(a,b) S ↔ Cross S a b := (across_key _ _).trans (crosses_pair _ _ _)

theorem simple_boundary (D : Finset (Key n)) (S : Finset (Fin n)) :
    boundary ends D S = edges (edgeGraph D) ↑S := by
  ext e
  unfold boundary edges
  rw [mem_filter,mem_filter,mem_edgeFinset,mem_edgeGraph,across_key]
  obtain ⟨u,v⟩ := e
  rw [crosses_pair,Sym2.mk_isDiag_iff]
  grind

theorem robust_graph (r : ℕ) (a b : Fin n) :
    Robust ends D r a b ↔ (edgeGraph D).IsEdgeReachable r a b := by
  rw [edgeReachable_iff_cut_lower]
  constructor
  · intro h S ha hb
    have hh := h S.toFinset (Or.inl ⟨by simpa using ha,by simpa using hb⟩)
    rwa [simple_boundary,Set.coe_toFinset] at hh
  · intro h S hs
    rw [simple_boundary]
    rcases hs with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact h _ ha hb
    · have hh := h (↑Sᶜ) (mem_compl.mpr ha) (by simpa using hb)
      rwa [← simple_boundary,boundary_compl,simple_boundary] at hh

theorem acyclic_of_forest (h : Forest ends D) : (edgeGraph D).IsAcyclic := by
  rw [isAcyclic_iff_forall_isBridge]
  rintro ⟨u,v⟩ he
  apply isBridge_iff.mpr
  intro hr
  have hh : (edgeGraph (D.erase s(u,v))).Reachable u v := by
    apply hr.mono
    intro a b hab
    obtain ⟨hab,hne⟩ := deleteEdges_adj.mp hab
    exact ⟨mem_erase.mpr ⟨hne,hab.1⟩,hab.2⟩
  have hs := (robust_graph 1 u v).mpr (isEdgeReachable_one.mpr hh)
  apply h s(u,v) ((mem_edgeGraph _ _).mp he).1
  intro S hS
  obtain ⟨e,hm⟩ := card_pos.mp (hs S ((across_pair _ _ _).mp hS))
  exact ⟨e,mem_filter.mp hm⟩

end LightEFTSpanners.Pack
