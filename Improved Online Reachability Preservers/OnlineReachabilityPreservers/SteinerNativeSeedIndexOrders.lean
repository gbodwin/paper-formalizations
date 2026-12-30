import OnlineReachabilityPreservers.SteinerBitOrders
import OnlineReachabilityPreservers.SteinerUnaryArcCountMachine

/-! Match the native all-pairs scan to the source decoder's canonical index orders. -/

namespace OnlineReachabilityPreservers

/-- The native unary vertex label is exactly the canonical rank on Fin n. -/
theorem steinerVertexIndex_fin_val {n : ℕ} (v : Fin n) :
    (steinerVertexIndex (Fin n) v).val = v.val := by
  change ((Finset.univ.orderIsoOfFin (rfl : (Finset.univ : Finset (Fin n)).card = Fintype.card (Fin n))).symm
    ⟨v,Finset.mem_univ v⟩).val = v.val
  rw [Finset.orderIsoOfFin_symm_apply,Fin.sort_univ,List.idxOf_finRange]

private theorem steinerAllArcQueries_lex (n : ℕ) :
    (steinerAllArcQueries n).Pairwise (fun a b => toLex a < toLex b) := by
  rw [steinerAllArcQueries,List.product,List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro u _
    rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange n).imp ?_
    intro x y order
    exact (Prod.Lex.toLex_lt_toLex (x := (u,x)) (y := (u,y))).mpr (Or.inr ⟨rfl,order⟩)
  · refine (List.pairwise_lt_finRange n).imp ?_
    intro a b order x hx y hy
    obtain ⟨left,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨right,_,rfl⟩ := List.mem_map.mp hy
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl order)

/-- Keep precisely the arcs marked present by the all-pairs membership table. -/
def steinerPresentArcQueries {n : ℕ} (G : Arcs (Fin n)) : List (Fin n × Fin n) :=
  (steinerAllArcQueries n).filter (fun e => decide (e ∈ G))

theorem steinerPresentArcQueries_mem {n : ℕ} (G : Arcs (Fin n)) (e : Fin n × Fin n) :
    e ∈ steinerPresentArcQueries G ↔ e ∈ G := by
  simp [steinerPresentArcQueries,steinerAllArcQueries_cover]

theorem steinerPresentArcQueries_nodup {n : ℕ} (G : Arcs (Fin n)) :
    (steinerPresentArcQueries G).Nodup :=
  (steinerAllArcQueries_nodup n).filter _

theorem steinerPresentArcQueries_length {n : ℕ} (G : Arcs (Fin n)) :
    (steinerPresentArcQueries G).length = G.card := by
  rw [← List.toFinset_card_of_nodup (steinerPresentArcQueries_nodup G)]
  congr 1
  ext e
  exact List.mem_toFinset.trans (steinerPresentArcQueries_mem G e)

private theorem steinerPresentArcQueries_keys {n : ℕ} (G : Arcs (Fin n)) :
    (G.map (toLex : (Fin n × Fin n) ≃ Fin n ×ₗ Fin n).toEmbedding).sort (· ≤ ·) =
      (steinerPresentArcQueries G).map toLex := by
  let lex : (Fin n × Fin n) ≃ Fin n ×ₗ Fin n := toLex
  let present := steinerPresentArcQueries G
  have same : (present.map lex).toFinset = G.map lex.toEmbedding := by
    ext item
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_map,Equiv.toEmbedding_apply]
    exact exists_congr (fun e => and_congr_left' (steinerPresentArcQueries_mem G e))
  have unique : (present.map lex).Nodup := (steinerPresentArcQueries_nodup G).map lex.injective
  rw [← same]
  apply (List.toFinset_sort (· ≤ ·) unique).mpr
  rw [List.pairwise_map]
  have ordered := (steinerAllArcQueries_lex n).filter (fun e => decide (e ∈ G))
  exact ordered.imp (fun h => h.le)

/-- Looking up a present arc by its unary position recovers the same
directed pair as the source decoder's inverse canonical rank. -/
theorem steinerPresentArcQueries_get {n : ℕ} (G : Arcs (Fin n)) (i : Fin G.card) :
    (steinerPresentArcQueries G).get (Fin.cast (steinerPresentArcQueries_length G).symm i) =
      ((steinerArcIndex G).symm i).val := by
  let lex : (Fin n × Fin n) ≃ Fin n ×ₗ Fin n := toLex
  let present := steinerPresentArcQueries G
  let keys := G.map lex.toEmbedding
  have keyCount : keys.card = G.card := Finset.card_map lex.toEmbedding
  have keyBound : i.val < (keys.sort (· ≤ ·)).length := by rw [Finset.length_sort,keyCount]; exact i.isLt
  have presentBound : i.val < present.length := by rw [steinerPresentArcQueries_length G]; exact i.isLt
  have mapBound : i.val < (present.map lex).length := by simpa only [List.length_map] using presentBound
  have eq := congrArg (fun xs : List (Fin n ×ₗ Fin n) => xs[i.val]?) (steinerPresentArcQueries_keys G)
  rw [List.getElem?_eq_getElem keyBound,List.getElem?_eq_getElem mapBound,List.getElem_map] at eq
  have getKey := Option.some.inj eq
  apply lex.injective
  change lex (present[i.val]'presentBound) = _
  have orderKey : lex ((steinerArcIndex G).symm i).val = keys.orderEmbOfFin keyCount i := by
    rfl
  rw [orderKey,Finset.orderEmbOfFin_apply]
  exact getKey.symm

/-- Turning a decoded vertex index back into a typed vertex keeps its numeric label. -/
theorem steinerVertexIndex_fin_symm_val {n : ℕ} (i : Fin (Fintype.card (Fin n))) :
    ((steinerVertexIndex (Fin n)).symm i).val = i.val := by
  rw [← steinerVertexIndex_fin_val ((steinerVertexIndex (Fin n)).symm i),Equiv.apply_symm_apply]

/-- The presence flags produced for all candidate rows select this same
ordered list, including loops and independent of the raw row order. -/
theorem steinerPresentArcQueries_flags {n : ℕ} (G : Arcs (Fin n)) :
    ((steinerAllArcQueries n).map (fun arc => (decide (arc ∈ G),arc))).filterMap
      (fun (keep,arc) => if keep then some arc else none) = steinerPresentArcQueries G := by
  unfold steinerPresentArcQueries
  generalize steinerAllArcQueries n = queries
  induction queries with
  | nil => rfl
  | cons edge queries ih =>
    simp at ih
    by_cases present : edge ∈ G <;> simp [present,ih]

end OnlineReachabilityPreservers
