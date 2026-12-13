import OnlineReachabilityPreservers.CrossingFrozen

/-! After the short starts have been erased, charge a disjoint family
of residual returns. The support includes both endpoints of every
step and both incidences on the repeated parent. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crossing
open Finset Detour MixedBlock OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W r : ℕ} {src : Fin p → List (Fin n)}

noncomputable def live (src : Fin p → List (Fin n)) (W r : ℕ) (i : Fin p) :=
  (src i).toFinset \ (starts src W r i).toFinset

/-- A set of cells used by one return. The interior path labels are
distinct even before splitting. Only the remaining cells may be used. -/
def Residual (src : Fin p → List (Fin n)) (W r h : ℕ)
    (F : Finset (ListBlockIndex src W × Fin n)) : Prop :=
  let P := marked src W (live src W r)
  ∃ (i j : ListBlockIndex src W) (d : ℕ) (v : Fin (d+1) → Fin n)
      (a : Fin d → ListBlockIndex src W),
    i ≠ j ∧ i.fst = j.fst ∧ r < d ∧ d ≤ h ∧
    (∀ t, i.fst ≠ (a t).fst) ∧ Function.Injective (Sigma.fst ∘ a) ∧
    v 0 ∈ P i ∧ v (Fin.last d) ∈ P j ∧ Before src i.fst (v (Fin.last d)) (v 0) ∧
    (∀ t, Before P (a t) (v t.castSucc) (v t.succ)) ∧
    F = insert (i,v 0) (insert (j,v (Fin.last d))
      (univ.biUnion fun t => {(a t,v t.castSucc),(a t,v t.succ)}))

/-- Measure the union by its actual size. Long and short members of
a packing need not use the same number of incidences. -/
def Packed (src : Fin p → List (Fin n)) (W r h : ℕ)
    (U : Finset (ListBlockIndex src W × Fin n)) : Prop :=
  ∃ family : Finset (Finset (ListBlockIndex src W × Fin n)),
    (∀ F ∈ family, Residual src W r h F) ∧
    (↑family : Set (Finset (ListBlockIndex src W × Fin n))).PairwiseDisjoint id ∧ U = family.biUnion id

theorem maximal (src : Fin p → List (Fin n)) (W r h : ℕ) :
    ∃ U, Packed src W r h U ∧ ∀ F, Residual src W r h F → ¬Disjoint F U := by
  classical
  let pool := univ.filter (Packed src W r h)
  have empty : ∅ ∈ pool := mem_filter.mpr ⟨mem_univ _,∅,by simp,by simp,by simp⟩
  obtain ⟨U,m,best⟩ := exists_max_image pool card ⟨_,empty⟩
  have ok := (mem_filter.mp m).2
  refine ⟨U,ok,?_⟩
  intro F good apart
  obtain ⟨fam,all,pair,eq⟩ := ok
  have larger : Packed src W r h (F ∪ U) := by
    refine ⟨insert F fam,?_,?_,by rw [eq,biUnion_insert];rfl⟩
    · exact fun B hb => (mem_insert.mp hb).elim (fun e => e.symm ▸ good) (all _)
    rw [coe_insert,Set.pairwiseDisjoint_insert]
    refine ⟨pair,fun B hb _ => ?_⟩
    exact apart.mono_right (by rw [eq]; exact subset_biUnion_of_mem id hb)
  have small := best (F ∪ U) (mem_filter.mpr ⟨mem_univ _,larger⟩)
  rw [card_union_of_disjoint apart] at small
  have pos : 0 < F.card := by
    obtain ⟨i,j,d,v,a,_,_,_,_,_,_,_,_,_,_,rfl⟩ := good
    exact card_pos.mpr ⟨_,mem_insert_self ..⟩
  omega

theorem erase_cover (ss : ∀ i, (src i).Nodup) (free : BridgeFree (Before src) (h+5))
    (large : 2 ≤ h) {U : Finset (ListBlockIndex src W × Fin n)}
    (hit : ∀ F, Residual src W r h F → ¬Disjoint F U) :
    ∃ pieces : ListBlockIndex src W → List (Fin n),
      (∀ j, (pieces j).Sublist (splitListPaths src W j)) ∧
      BridgeFree (Before pieces) (h+5) ∧
      (∑ i, (src i).length) ≤ (∑ j, (pieces j).length) + cost src W r + U.card := by
  classical
  let T := live src W r
  let P := marked src W T
  have sub (j) : (P j).Sublist (splitListPaths src W j) := List.filter_sublist
  have ssP j := (sub j).nodup (List.filter_sublist.nodup (ss j.fst))
  have step {j x y} (s : Before P j x y) : Before src j.fst x y :=
    (splitListPaths_disjointContiguousPieces src W).project ss
      (listBefore_of_sublist (List.filter_sublist.nodup (ss j.fst)) (sub j) s)
  refine ⟨erasePieceIncidences P U,fun j =>
    (erasePieceIncidences_sublist P U j).trans (sub j),?_,?_⟩
  · apply fullBridgeFree_after_crossed_parent_return_erasure Sigma.fst ssP (fun {_ _ _} => step)
      (fun {i j _} ne same a b => splitListPaths_disjoint ne same
        ((sub i).subset a) ((sub j).subset b)) free (by omega)
    intro i j d ne same short v a other inj left right rev chain
    have far : r < d := by
      by_contra! near
      have path := Route.of_fin (rows := src) v (Sigma.fst ∘ a) (fun t => step (chain t))
      obtain ⟨on,cx,m⟩ := mem_marked.mp left
      obtain ⟨_,cy,_⟩ := mem_marked.mp right
      apply (mem_sdiff.mp m).2
      apply List.mem_toFinset.mpr
      apply mem_starts.mpr
      refine ⟨on,_,_,path,List.nodup_ofFn.mpr inj,?_,by rw [List.length_ofFn];exact near,rev.1,?_⟩
      · intro member
        obtain ⟨t,e⟩ := List.mem_ofFn.mp member
        exact other t e.symm
      refine lt_of_le_of_ne (Nat.div_le_div_right rev.2.2.le) ?_
      intro eq
      apply ne
      rcases i with ⟨i,u⟩
      rcases j with ⟨j,w⟩
      change i = j at same
      subst j
      exact congrArg (fun z => (⟨i,z⟩ : ListBlockIndex src W))
        (Fin.ext (cx.symm.trans (eq.symm.trans cy)))
    by_contra! miss
    apply hit _ ⟨i,j,d,v,a,ne,same,far,by omega,other,inj,left,right,rev,chain,rfl⟩
    apply Finset.disjoint_left.mpr
    intro cell m
    rcases mem_insert.mp m with rfl|rest
    · exact miss.1
    rcases mem_insert.mp rest with rfl|tail
    · exact miss.2.1
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp tail
    rcases mem_insert.mp ht with rfl|one
    · exact (miss.2.2 t).1
    obtain rfl := mem_singleton.mp one
    exact (miss.2.2 t).2
  have total : (∑ j, (P j).length) + cost src W r = ∑ i, (src i).length := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (src i).toFinset W),
      (P j).length) + (∑ i, (starts src W r i).length) = _
    rw [Fintype.sum_sigma,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have subset : (starts src W r i).toFinset ⊆ (src i).toFinset :=
      fun x m => List.mem_toFinset.mpr (mem_starts.mp (List.mem_toFinset.mp m)).1
    have tally := MixedBlock.mass (src i) (ss i) (T i) sdiff_subset W
    have nd : (starts src W r i).Nodup := List.filter_sublist.nodup (ss i)
    exact (congrArg₂ (· + ·) tally (List.toFinset_card_of_nodup nd).symm).trans
      ((card_sdiff_add_card_eq_card subset).trans (List.toFinset_card_of_nodup (ss i)))
  have charge := erasePieceIncidences_mass_add_loss ssP univ U
  have cap : (pieceIncidences P univ ∩ U).card ≤ U.card := card_le_card inter_subset_right
  omega

end OnlineReachabilityPreservers.Crossing
