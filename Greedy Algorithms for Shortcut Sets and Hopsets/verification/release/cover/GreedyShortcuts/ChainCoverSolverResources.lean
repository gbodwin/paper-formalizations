import GreedyShortcuts.ChainCoverPreparedFlows

/-! The dimensions and integral data bounds of the literal packed requests
used by the almost-linear flow reduction. -/

namespace GreedyShortcuts.ChainCoverFlow

open PriceInput

/-- A bound on the integer quantities of a packed min-cost flow request. -/
structure PriceInput.Request.DataBound {n : ℕ} (r : Request n) (U C : ℕ) : Prop where
  capacity : ∀ a ∈ r.arcs, a.limit ≤ U
  cost : ∀ a ∈ r.arcs, a.arc.cost.natAbs ≤ C
  supply : ∀ v : Fin n, r.supply[v.val].natAbs ≤ U

namespace SparseInput

theorem Prepared.Matches.edges_length_eq {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) : p.edges.length = (strictRecords records).length := by
  classical
  let decode : Fin p.labels.size × Fin p.labels.size → ℕ × ℕ :=
    fun e => (p.label e.1,p.label e.2)
  have hi : Function.Injective decode := fun _ _ h =>
    Prod.ext (hp.injective (congrArg Prod.fst h)) (hp.injective (congrArg Prod.snd h))
  have hnames : (p.edges.map decode).toFinset = (strictRecords records).toFinset := by
    ext e
    simp only [List.mem_toFinset,List.mem_map,strictRecords_mem]
    constructor
    · rintro ⟨⟨u,v⟩,he,rfl⟩
      exact (hp.edges u v).mp he
    · intro h
      obtain ⟨u,hu⟩ := (hp.vertices e.1).mpr ⟨e,h.1,h.2,Or.inl rfl⟩
      obtain ⟨v,hv⟩ := (hp.vertices e.2).mpr ⟨e,h.1,h.2,Or.inr rfl⟩
      refine ⟨(u,v),(hp.edges u v).mpr ?_,Prod.ext hu hv⟩
      rwa [hu,hv]
  have hc := congrArg Finset.card hnames
  rwa [List.toFinset_card_of_nodup (hp.nodup.map hi),
    List.toFinset_card_of_nodup (strictRecords_nodup records),List.length_map] at hc

theorem preparedSplitRequest_length (p : Prepared) (ell : ℕ) :
    (preparedSplitRequest p ell).arcs.length = p.edges.length+6*p.labels.size+1 := by
  simp only [preparedSplitRequest,List.length_map,arcs_length,List.length_finRange]

theorem preparedPriceRequest_length_le (p : Prepared) (ell : ℕ) (first : List ℕ) :
    (preparedPriceRequest p ell first).arcs.length ≤
      4*p.labels.size+2+2*(preparedSplitRequest p ell).arcs.length := by
  unfold preparedPriceRequest
  rw [auxiliaryArcs_length]
  simpa only [preparedSplitRequest,List.length_map] using
    Nat.add_le_add_left (residualArcs_length (min ell p.labels.size) p.edges first) (4*p.labels.size+2)

theorem preparedSplitRequest_dataBound (p : Prepared) (ell : ℕ) :
    (preparedSplitRequest p ell).DataBound (4*p.labels.size+2) 1 := by
  let N := p.labels.size
  let k := min ell N
  have hk : k ≤ 4*N+2 := (min_le_right _ _).trans (by omega)
  constructor
  · intro a ha
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    exact arcs_limit_le k (4*N+2) hk (by omega) _ _ a' ha'
  · intro a ha
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    exact arcs_cost_abs_le k _ _ a' ha'
  · intro v
    simp only [preparedSplitRequest,Vector.getElem_ofFn]
    split
    · simpa only [Int.natAbs_natCast] using hk
    · split
      · simpa only [Int.natAbs_neg,Int.natAbs_natCast] using hk
      · exact Nat.zero_le _

theorem preparedPriceRequest_dataBound (p : Prepared) (ell : ℕ) (first : List ℕ) :
    (preparedPriceRequest p ell first).DataBound (4*p.labels.size+2) 1 := by
  constructor
  · intro a ha
    exact (auxiliaryArc_limit _ a ha).le
  · intro a ha
    exact auxiliaryArc_cost_abs_le _ (residualArcs_cost_abs_le _ _ _) a ha
  · intro v
    simp only [preparedPriceRequest,auxiliarySupply,Vector.getElem_ofFn]
    split
    · exact (Int.natAbs_natCast (4*p.labels.size+2)).le
    · omega

/-- Concrete input-size and data bounds in terms of the number of
distinct strict edges before compact indexing. The auxiliary data bound
holds for every first amount list, regardless of feasibility. -/
theorem preparedRequests_resource_bounds {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (ell : ℕ) (first : List ℕ) :
    let m := (strictRecords records).length
    4*p.labels.size+2 ≤ 8*m+2 ∧
      (preparedSplitRequest p ell).arcs.length ≤ 13*m+1 ∧
      (preparedPriceRequest p ell first).arcs.length ≤ 34*m+4 ∧
      (preparedSplitRequest p ell).DataBound (8*m+2) 1 ∧
      (preparedPriceRequest p ell first).DataBound (8*m+2) 1 := by
  let m := (strictRecords records).length
  have hn : p.labels.size ≤ 2*m := hp.size_le
  have hv : 4*p.labels.size+2 ≤ 8*m+2 := by omega
  have h1 : (preparedSplitRequest p ell).arcs.length ≤ 13*m+1 := by
    rw [preparedSplitRequest_length,hp.edges_length_eq]
    change m+6*p.labels.size+1 ≤ 13*m+1
    omega
  have h2 := preparedPriceRequest_length_le p ell first
  have hmono {n : ℕ} {r : Request n} (h : r.DataBound (4*p.labels.size+2) 1) :
      r.DataBound (8*m+2) 1 :=
    ⟨fun a ha => (h.capacity a ha).trans hv,h.cost,fun v => (h.supply v).trans hv⟩
  exact ⟨hv,h1,by omega,hmono (preparedSplitRequest_dataBound p ell),
    hmono (preparedPriceRequest_dataBound p ell first)⟩

end SparseInput
end GreedyShortcuts.ChainCoverFlow
