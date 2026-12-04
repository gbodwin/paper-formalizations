import OnlineReachabilityPreservers.FullMarkedQuarterChargeAudit
import OnlineReachabilityPreservers.FullMarkedRowOrder
import OnlineReachabilityPreservers.MarkedCycleTransversal

/-! Grouping reverse pairs by direction separates their occupied degree
copies and removes the copied-row charge in the regular example. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

private theorem walk_tag_eq_of_mem_support {A T : Type*}
    {G : SimpleGraph A} (tag : A → T) (fixed : ∀ {u v}, G.Adj u v → tag u = tag v)
    {a b : A} (w : G.Walk a b) {v : A} (on : v ∈ w.support) :
    tag v = tag a := by
  induction w with
  | nil => simpa using congrArg tag (by simpa using on : v = _)
  | cons adj tail ih =>
      simp only [Walk.support_cons, List.mem_cons] at on
      exact on.elim (fun eq => congrArg tag eq) (fun mem => (ih mem).trans (fixed adj).symm)

/-- A projection preserving graph adjacency and injective within each
tag class preserves absence of short cycle pairs when edges stay within
tag classes. -/
theorem NoShortCyclePair.of_tag_projection {A B T : Type*} {G : SimpleGraph A}
    {H : SimpleGraph B} {k : ℕ} (free : NoShortCyclePair H k) (f : G →g H)
    (tag : A → T) (fixed : ∀ {u v}, G.Adj u v → tag u = tag v)
    (injective : ∀ t, Set.InjOn f {v | tag v = t}) :
    NoShortCyclePair G k := by
  intro a x y xc yc disjoint
  let S : Set A := {v | tag v = tag a}
  let g := (SimpleGraph.Embedding.induce (G := G) S).toHom
  let origin : S := ⟨a,rfl⟩
  let u : (G.induce S).Walk origin origin := x.induce S (fun _ e => walk_tag_eq_of_mem_support tag fixed x e)
  let v : (G.induce S).Walk origin origin := y.induce S (fun _ e => walk_tag_eq_of_mem_support tag fixed y e)
  have mapU : u.map g = x := x.map_induce (s := S) _
  have mapV : v.map g = y := y.map_induce (s := S) _
  have uc : u.IsCycle := (Walk.isCycle_map_iff_of_injective (f := g) Subtype.val_injective).mp (mapU.symm ▸ xc)
  have vc : v.IsCycle := (Walk.isCycle_map_iff_of_injective (f := g) Subtype.val_injective).mp (mapV.symm ▸ yc)
  have apart : Disjoint u.edgeSet v.edgeSet := by
    refine Set.disjoint_left.mpr fun e first second => ?_
    have inX : Sym2.map g e ∈ x.edgeSet :=
      mapU ▸ (show Sym2.map g e ∈ (u.map g).edgeSet by
        rw [Walk.edgeSet_map]
        exact Set.mem_image_of_mem _ first)
    have inY : Sym2.map g e ∈ y.edgeSet :=
      mapV ▸ (show Sym2.map g e ∈ (v.map g).edgeSet by
        rw [Walk.edgeSet_map]
        exact Set.mem_image_of_mem _ second)
    exact Set.disjoint_left.mp disjoint inX inY
  have pull : NoShortCyclePair (G.induce S) k :=
    free.of_injective_hom (f.comp g) (fun a b e => Subtype.ext (injective (tag origin.val) a.property b.property e))
  have long := pull origin u v uc vc apart
  change 2*k < x.length + y.length
  have lenU : u.length = x.length :=
    (show (u.map g).length = u.length by simp).symm.trans
      (congrArg (fun w : G.Walk a a => w.length) mapU)
  have lenV : v.length = y.length :=
    (show (v.map g).length = v.length by simp).symm.trans
      (congrArg (fun w : G.Walk a a => w.length) mapV)
  rw [← lenU, ← lenV]
  exact long

/-- When no short pairs survive, all marked components have size at
most one and the row charge vanishes at every width of at least four. -/
theorem markedRowComponentOverflow_eq_zero_of_no_short_pairs {p : ℕ} {V : Type*}
    [DecidableEq V] (paths : Fin p → List V) {k L : ℕ}
    (free : NoShortCyclePair (pathIncidenceGraph paths) k) (wide : 4 ≤ L) :
    markedRowComponentOverflow paths k L = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases fits : (paths i).toFinset.card ≤ L
  · exact packingComponentOverflow_eq_zero_of_card_le _ (by
      rw [Fintype.card_coe, markedComponentLocalLimit, ite_eq_left fits]
      exact fits)
  · apply sum_eq_zero
    intro c _
    have emptyGraph (a b) : ¬ (markedRowGroupGraph paths k i).Adj a b := by
      intro adjacency
      obtain ⟨_, x, y, xc, yc, apart, small, _, _⟩ := adjacency
      exact (free (.inl i) x y xc yc apart).not_ge small
    have small := component_card_le_one_of_no_edges emptyGraph c
    simp only [markedComponentLocalLimit, ite_eq_right fits]
    exact Nat.sub_eq_zero_of_le (small.trans (by omega))


/-- Number all first members of the row pairs before all second members. -/
def groupedPairRowIndex (n : ℕ) : Fin n × Fin 2 ≃ Fin (n*2) :=
  (Equiv.prodComm (Fin n) (Fin 2)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm 2 n)))

private theorem groupedPairRowIndex_val {n : ℕ} (g : Fin n) (side : Fin 2) :
    (groupedPairRowIndex n (g,side)).val = g.val+n*side.val := rfl

/-- If every vertex has degree equal to the copying width in each
cohort, its occurrences in the two cohorts use blocks zero and one. -/
theorem splitListVertices_grouped_pair_tag {n : ℕ} {V : Type*} [LinearOrder V]
    (paths : Fin (n*2) → List V) (base : Fin n → List V) {width : ℕ} (positive : 0 < width)
    (support : ∀ g s, (paths (groupedPairRowIndex n (g,s))).toFinset = (base g).toFinset)
    (regular : ∀ v, (occurrences (fun g => (base g).toFinset) v).card = width)
    (g : Fin n) (side : Fin 2) (x : ListVertexBlockIndex paths width)
    (on : x ∈ splitListVertices paths width (groupedPairRowIndex n (g,side))) :
    x.snd.val = side.val := by
  classical
  let label := groupedPairRowIndex n
  let arr (i : Fin (n*2)) := (paths i).toFinset
  rw [← List.mem_toFinset, splitListVertices_toFinset] at on
  change x ∈ splitVertices arr width (label (g,side)) at on
  unfold splitVertices at on
  simp only [mem_map, mem_attach, true_and] at on
  obtain ⟨v,rfl⟩ := on
  let S := occurrences (fun g => (base g).toFinset) v.val
  let T := occurrences arr v.val
  let A := S.map ⟨fun h => label (h,0), fun _ _ eq => congrArg Prod.fst (label.injective eq)⟩
  have all : T = (S ×ˢ (univ : Finset (Fin 2))).map label.toEmbedding := by
    ext i
    obtain ⟨⟨h,s⟩,rfl⟩ := label.surjective i
    simp [T, S, arr, label, mem_occurrences, support]
  have cohort (h : Fin n) (s : Fin 2) : label (h,s) ∈ T ↔ h ∈ S := by
    rw [all]
    simp
  have count : T.card = width*2 := by
    rw [all, card_map, card_product, card_univ, Fintype.card_fin, show S.card = width from regular _]
  have firstCount : A.card = width := by rw [card_map, show S.card = width from regular _]
  have present : label (g,side) ∈ T := mem_occurrences.mpr v.property
  have earlier (a b : Fin n) : label (a,0) < label (b,1) := by
    change (groupedPairRowIndex n (a,0)).val < (groupedPairRowIndex n (b,1)).val
    simp only [groupedPairRowIndex_val, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, add_zero]
    have h := a.isLt
    omega
  have rank (s : Fin 2) (present : label (g,s) ∈ T) :
      (predecessors T (label (g,s))).card / width = s.val := by
    fin_cases s
    · have subsetA : predecessors T (label (g,0)) ⊆ A := by
        intro i before
        obtain ⟨⟨h,s⟩,rfl⟩ := label.surjective i
        have mem := (mem_filter.mp before).1
        fin_cases s
        · exact mem_map.mpr ⟨h, (cohort h 0).mp mem, rfl⟩
        · exact ((earlier g h).not_gt (show label (h,1) < label (g,0) from (mem_filter.mp before).2)).elim
      have own : label (g,0) ∈ A := mem_map.mpr ⟨g, (cohort g 0).mp present, rfl⟩
      have short : (predecessors T (label (g,0))).card < width := by
        rw [← firstCount]
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨subsetA, ?_⟩
        intro e
        have earlierSelf : label (g,0) ∈ predecessors T (label (g,0)) := by
          rw [e]
          exact own
        exact (lt_irrefl _) (mem_filter.mp earlierSelf).2
      exact Nat.div_eq_of_lt short
    · have subsetA : A ⊆ predecessors T (label (g,1)) := by
        intro i onA
        obtain ⟨h,hS,rfl⟩ := mem_map.mp onA
        exact mem_filter.mpr ⟨(cohort h 0).mpr hS, earlier h g⟩
      have lower : width ≤ (predecessors T (label (g,1))).card :=
        firstCount ▸ card_le_card subsetA
      have upper : (predecessors T (label (g,1))).card < width*2 := by
        rw [← count]
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
        intro e
        have earlierSelf : label (g,1) ∈ predecessors T (label (g,1)) := by
          rw [e]
          exact present
        exact (lt_irrefl _) (mem_filter.mp earlierSelf).2
      exact (Nat.div_eq_iff positive).mpr (by simp; omega)
  exact rank side present

/-- Grouping the rows by polarity makes the copied incidence graph a
tag-preserving projection onto the original support graph. -/
theorem splitListVertices_grouped_pair_no_short_pairs {n : ℕ} {V : Type*} [LinearOrder V]
    (paths : Fin (n*2) → List V) (base : Fin n → List V) {width k : ℕ} (positive : 0 < width)
    (support : ∀ g s, (paths (groupedPairRowIndex n (g,s))).toFinset = (base g).toFinset)
    (regular : ∀ v, (occurrences (fun g => (base g).toFinset) v).card = width)
    (free : NoShortCyclePair (pathIncidenceGraph base) k) :
    NoShortCyclePair (pathIncidenceGraph (splitListVertices paths width)) k := by
  let label := groupedPairRowIndex n
  let owner (i : Fin (n*2)) := (label.symm i).1
  let side (i : Fin (n*2)) := (label.symm i).2
  let C := splitListVertices paths width
  have origin {i x} (on : x ∈ C i) : x.fst ∈ base (owner i) := by
    obtain ⟨⟨g,s⟩,rfl⟩ := label.surjective i
    have project : x.fst ∈ paths (label (g,s)) := by
      rw [← splitListVertices_project paths width (label (g,s))]
      exact List.mem_map_of_mem on
    have setOn := List.mem_toFinset.mpr project
    rw [support g s] at setOn
    simpa only [owner, Equiv.symm_apply_apply] using List.mem_toFinset.mp setOn
  have tags {i x} (on : x ∈ C i) : x.snd.val = (side i).val := by
    obtain ⟨⟨g,s⟩,rfl⟩ := label.surjective i
    simpa only [side, Equiv.symm_apply_apply] using
      splitListVertices_grouped_pair_tag paths base positive support regular g s x on
  let f : pathIncidenceGraph C →g pathIncidenceGraph base :=
    pathIncidenceGraph_hom owner (·.fst) (fun {_ _} e => origin e)
  let tag : Fin (n*2) ⊕ ListVertexBlockIndex paths width → ℕ := Sum.elim (fun i => (side i).val) (fun x => x.snd.val)
  apply free.of_tag_projection f tag
  · rintro (i|v) (j|w) adj
    · exact adj.elim
    · exact (tags adj).symm
    · exact tags adj
    · exact adj.elim
  · intro s x hx y hy eq
    rcases x with i | v <;> rcases y with j | w
    · apply congrArg Sum.inl
      apply label.symm.injective
      apply Prod.ext
      · exact Sum.inl.inj eq
      · exact Fin.ext (hx.trans hy.symm)
    · cases eq
    · cases eq
    · apply congrArg Sum.inr
      refine Sigma.ext (Sum.inr.inj eq) ?_
      have tagsEq : v.snd.val = w.snd.val := hx.trans hy.symm
      cases v
      cases w
      simp only at tagsEq
      cases (Sum.inr.inj eq : _ = _)
      exact heq_of_eq (Fin.ext tagsEq)


/-- The same regular full-free quarter has charge at least seven eighths
of the mass in adjacent pair order and zero charge after grouping the
two directions. Both orders use exactly the same rows and vertex labels. -/
theorem exists_full_free_quarter_row_order_zero_charge (width k : ℕ)
    (large : 8 ≤ width) (even : Even width) (cutoff : 4 ≤ k) :
    ∃ n : ℕ, 0 < n ∧ ∃ paths : Fin (n*2) → List (Fin n),
      (∀ i, (paths i).Nodup) ∧ BridgeFree (SourceAudit.BeforeIn paths) k ∧
      (∀ i, (paths i).length = width) ∧
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card = 2*width) ∧
      listOutputAverageCaps paths ∧
      7*(∑ i, (paths i).length) ≤ 8*quarterCopiedRowCharge paths k (4*n) (8*n) ∧
      ∃ order : Equiv.Perm (Fin (n*2)), quarterCopiedRowCharge (paths ∘ order) k (4*n) (8*n) = 0 := by
  obtain ⟨n, pos, base, paths, baseFree, regular, support, simple, free, length, degree, caps⟩ :=
    exists_regular_full_free_reversed_row_pairs width k (by omega)
  let order := (groupedPairRowIndex n).symm.trans (consecutivePairRowIndex n)
  let grouped := paths ∘ order
  have groupedSupport (g : Fin n) (s : Fin 2) :
      (grouped (groupedPairRowIndex n (g,s))).toFinset = (base g).toFinset := by
    simpa only [grouped, order, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      using support g s
  have mass : (∑ i, (grouped i).length) = n*2*width := by
    have rowLength i : (grouped i).length = width := length _
    simp [rowLength,Nat.mul_assoc]
  have Dvalue : 2*(∑ i, (grouped i).length)/(4*n) = width := by
    rw [mass, show 2*(n*2*width) = (4*n)*width by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  have Lvalue : 2*(∑ i, (grouped i).length)/(8*n) = width/2 := by
    rw [mass, show 2*(n*2*width) = (4*n)*width by ring, show 8*n = (4*n)*2 by ring,
      Nat.mul_div_mul_left _ _ (by omega : 0 < 4*n)]
  refine ⟨n, pos, paths, simple, free, length, degree, caps, ?_, order, ?_⟩
  · exact quarterCopiedRowCharge_ge_of_paired_supports paths pos large even cutoff simple length
      (fun g => (support g 0).trans (support g 1).symm)
  · change quarterCopiedRowCharge grouped k (4*n) (8*n) = 0
    unfold quarterCopiedRowCharge
    dsimp only
    rw [Dvalue, Lvalue]
    exact markedRowComponentOverflow_eq_zero_of_no_short_pairs _
      (splitListVertices_grouped_pair_no_short_pairs grouped base (by omega)
        groupedSupport regular baseFree) (by omega)

end OnlineReachabilityPreservers
