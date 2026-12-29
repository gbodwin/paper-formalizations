import LocalError.Segments

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V}

theorem Split.collapse (D : N.Split) (K : Finset (Sym2 (Option V))) :
    ∃ H, N.Valid H ∧ N.weight H ≤ D.net.weight K ∧
      ∀ s t r, D.net.Route K (some s) (some t) r → N.Route H s t r := by
  classical
  let R := (univ : Finset (Sym2 V)).filter
    (fun e => e ∈ N.G.edgeSet ∧ e ≠ D.e ∧ e.map some ∈ K)
  have hv : N.Valid R := fun _ h => (mem_filter.mp h).2.1
  have hsub : R.image (Sym2.map some) ⊆ K := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    exact (mem_filter.mp he).2.2.2
  have he : D.e ∉ R := fun h => (mem_filter.mp h).2.2.1 rfl
  have old (x y : V) (a : N.G.Adj x y) (hne : s(x,y) ≠ D.e) (h : s(some x,some y) ∈ K) :
      s(x,y) ∈ R := mem_filter.mpr ⟨mem_univ _,N.G.mem_edgeSet.mpr a,hne,h⟩
  by_cases h : mid D.u ∈ K ∧ mid D.v ∈ K
  · refine ⟨insert D.e R,?_,?_,fun _ _ _ => D.back ⟨?_,?_⟩⟩
    · intro e' he'
      rcases mem_insert.mp he' with rfl|hm
      · exact N.G.mem_edgeSet.mpr D.edge
      exact hv _ hm
    · rw [← D.weightExpand (mem_insert_self _ R)]
      apply weight_mono
      rw [expand,rest,erase_insert he]
      exact insert_subset h.1 (insert_subset h.2 hsub)
    · exact fun _ _ a hn hm => mem_insert_of_mem (old _ _ a hn hm)
    · exact fun _ _ => mem_insert_self _ _
  · refine ⟨R,hv,?_,fun _ _ _ => D.back ⟨old,fun hu hv' => (h ⟨hu,hv'⟩).elim⟩⟩
    apply le_trans _ (D.net.weight_mono hsub)
    unfold weight
    rw [sum_image (Sym2.map.injective (Option.some_injective _)).injOn]
    simp

variable {W : Type} [Fintype W] [DecidableEq W]

structure Transfer (N : Network V) (T : Finset (Sym2 V)) (M : Network W)
    (U : Finset (Sym2 W)) (φ : V → W) (F : Finset (Sym2 V) → Finset (Sym2 W)) : Prop where
  inj : Function.Injective φ
  seed : F T = U
  mono : ∀ H J, H ⊆ J → F H ⊆ F J
  valid : ∀ H, N.Valid H → M.Valid (F H)
  conn : ∀ H, N.Connected H → M.Connected (F H)
  cost : ∀ H, T ⊆ H → M.weight (F H) = N.weight H
  metric : ∀ H, T ⊆ H → ∀ s t r, M.Route (F H) (φ s) (φ t) r ↔ N.Route H s t r
  host : ∀ s t r, M.Route univ (φ s) (φ t) r ↔ N.Route univ s t r
  project : ∀ K, ∃ H, N.Valid H ∧ N.weight H ≤ M.weight K ∧
    ∀ s t r, M.Route K (φ s) (φ t) r → N.Route H s t r
  lift : ∀ s t (p : N.G.Walk s t) (w : ℝ), (∀ e ∈ p.edges, N.w e ≤ w) →
    ∃ q : M.G.Walk (φ s) (φ t), M.cost q = N.cost p ∧ ∀ e ∈ q.edges, M.w e ≤ w
  old : ∀ e ∉ T, M.w (e.map φ) = N.w e ∧ ∀ H, e.map φ ∈ F H ↔ e ∈ H

theorem Split.transfer (D : N.Split) {T : Finset (Sym2 V)} (ht : D.e ∈ T) :
    N.Transfer T D.net (D.expand T) some D.expand := by
  refine ⟨Option.some_injective _,rfl,?_,fun _ => D.valid,fun _ => D.connected,
    fun _ h => D.weightExpand (h ht),fun _ h _ _ _ => D.metric (h ht),?_,D.collapse,fun _ _ => D.lift,?_⟩
  · intro H J h
    exact insert_subset_insert _ (insert_subset_insert _ (image_mono (Sym2.map some) (erase_subset_erase _ h)))
  · intro s t r
    exact ⟨D.back ⟨fun _ _ _ _ _ => mem_univ _,fun _ _ => mem_univ _⟩,
      fun h => (D.forward h).mono (subset_univ _)⟩
  · intro e he
    have hn : e ≠ D.e := fun h => he (h.symm ▸ ht)
    exact ⟨D.oldPrice _,fun H => (D.oldMem H e).trans (and_iff_right hn)⟩
end LocalError.Network
