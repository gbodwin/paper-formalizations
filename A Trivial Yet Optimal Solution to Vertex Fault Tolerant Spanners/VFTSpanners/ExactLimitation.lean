import VFTSpanners.EdgeLimitation

namespace VFTSpanners
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

/-- Padding the vertex set preserves the budget of an edge blocking set. -/
theorem IsEdgeBlockingSet.pad {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {g : ℕ} {B : Finset (Sym2 V × Sym2 V)}
    (h : IsEdgeBlockingSet G g B) (f : V ↪ W) :
    ∃ D : Finset (Sym2 W × Sym2 W), IsEdgeBlockingSet (G.map f) g D ∧ D.card ≤ B.card := by
  let t := Sym2.map f
  have hem (e : Sym2 V) (he : e ∈ G.edgeSet) : t e ∈ (G.map f).edgeSet := by
    rw [G.edgeSet_map f]
    exact Set.mem_image_of_mem _ he
  refine ⟨B.image (fun z => (t z.1,t z.2)),⟨?_,?_⟩,card_image_le⟩
  · intro d e hde
    obtain ⟨⟨u,v⟩,hz,hz'⟩ := mem_image.mp hde
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz'
    obtain ⟨hu,hv,hn⟩ := h.1 hz
    exact ⟨hem u hu,hem v hv,(Sym2.map.injective f.injective).ne hn⟩
  · intro a p hp hl
    have ha : ∃ u, f u = a := by
      cases p with
      | nil => exact (hp.ne_nil rfl).elim
      | cons h p => exact ⟨h.2.choose,h.2.choose_spec.choose_spec.2.1⟩
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,hv,q,hq⟩ := lift_map_walk G f p u rfl
    have hvu : v = u := f.injective hv
    subst v
    simp only [Walk.copy_rfl_rfl] at hq
    subst p
    obtain ⟨d,e,hde,hd,he⟩ := h.2 q (Walk.IsCycle.of_map hp) (by simpa using hl)
    rw [Walk.edges_map]
    exact ⟨t d,t e,mem_image.mpr ⟨(d,e),hde,rfl⟩,
      List.mem_map.mpr ⟨d,hd,rfl⟩,List.mem_map.mpr ⟨e,he,rfl⟩⟩

/-- Exact finite construction for any number of clusters and copies fitting
in n vertices, including the case of an empty base graph. -/
theorem limitation_construction (n m t g : ℕ) (hfit : m*t ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (B : Finset (Sym2 (Fin n) × Sym2 (Fin n))),
      H.edgeFinset.card = extremalEdges m g * t^2 ∧
      IsEdgeBlockingSet H g B ∧ B.card ≤ 2*(t-1)*H.edgeFinset.card := by
  obtain ⟨H,B,_,he,hB,hc⟩ := edge_blocking_limitation m t g
  let f := (Fintype.equivFin (Fin m × Fin t)).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card (Fin m × Fin t) ≤ n by simpa using hfit))
  obtain ⟨D,hD,hd⟩ := hB.pad f
  have heq : ∀ J : SimpleGraph (Fin n), J = H.map f → J.edgeFinset.card = H.edgeFinset.card := by
    intro J hJ
    subst J
    convert card_edgeFinset_map f H using 2
    ext e
    simp [H.edgeSet_map f]
  specialize heq _ rfl
  refine ⟨H.map f,D,?_,hD,?_⟩
  · exact heq.trans (he.trans (Nat.mul_comm _ _))
  · apply le_trans _ (Nat.mul_le_mul_left _ heq.ge)
    exact hd.trans hc

/-- Page 3 limitation. No restriction on k or upper bound on f.
As in the repository, n/f denotes integer division. -/
theorem edge_blocking_limitation_all_n (n k f : ℕ) (hf : 1 ≤ f) :
    ∃ (H : SimpleGraph (Fin n)) (B : Finset (Sym2 (Fin n) × Sym2 (Fin n))),
      f^2 * extremalEdges (n/f) (k+1) ≤ 9 * H.edgeFinset.card ∧
      IsEdgeBlockingSet H (k+1) B ∧ B.card ≤ f*H.edgeFinset.card := by
  let t := max 1 (f/2)
  have hfit := (Nat.mul_le_mul_left (n/f) (show t ≤ f by omega)).trans
    (Nat.div_mul_le_self n f)
  obtain ⟨H,B,he,hB,hc⟩ := limitation_construction n (n/f) t (k+1) hfit
  refine ⟨H,B,?_,hB,hc.trans (Nat.mul_le_mul_right _ (by omega))⟩
  rw [he]
  have h := Nat.pow_le_pow_left (show f ≤ 3*t by omega) 2
  exact (Nat.mul_le_mul_right _ h).trans (by ring_nf; exact le_rfl)

end VFTSpanners
