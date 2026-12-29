import Better.Rates
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {x y : V} {n : ℕ}

/-- A covered vertex class admits exact distances internally. -/
def ExactClass (G H : SimpleGraph V) (S : Finset V) :=
  ∀ u ∈ S, ∀ v ∈ S, H.edist u v ≤ G.edist u v

noncomputable def vertices (w : Walk (arcs G) x y n) : Finset V := by
  classical exact (range (n+1)).image w.atV

theorem mem_vertices (w : Walk (arcs G) x y n) (i : ℕ) (hi : i ≤ n) :
    w.atV i ∈ vertices w := by
  classical exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩

theorem new_edges (sub : H ≤ G) (eq : G.edist x y = n) (w : Walk (arcs G) x y n)
    (opt : ∀ v : Walk (arcs G) x y n, (missing H w).card ≤ (missing H v).card)
    (S : Finset V) (cl : ExactClass G H S) {i j : ℕ}
    (_mi : i ∈ missing H w) (mj : j ∈ missing H w)
    (hi : w.atV (i+1) ∈ S) (hj : w.atV (j+1) ∈ S) : ¬i < j := by
  intro lt
  obtain ⟨jlim,miss⟩ := mem_missing.mp mj
  have d := cl _ hi _ hj
  rw [segment_distance eq w (show i+1 ≤ j+1 by omega) jlim] at d
  exact miss (no_missing sub eq w opt (by omega) jlim d lt (by omega))

theorem growth_bound [DecidableEq V] (sub : H ≤ G) (eq : G.edist x y = n)
    (w : Walk (arcs G) x y n)
    (opt : ∀ v : Walk (arcs G) x y n, (missing H w).card ≤ (missing H v).card)
    (C : Finset (Finset V)) (exactC : ∀ S ∈ C, ExactClass G H S) :
    (missing H w).card ≤ C.card + (vertices w \ C.biUnion id).card := by
  classical
  let A := fun S : Finset V => (missing H w).filter (fun i => w.atV (i+1) ∈ S)
  have each (S) (hs : S ∈ C) : (A S).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨mi,ui⟩ := mem_filter.mp hi
    obtain ⟨mj,uj⟩ := mem_filter.mp hj
    have a := new_edges sub eq w opt S (exactC S hs) mi mj ui uj
    have b := new_edges sub eq w opt S (exactC S hs) mj mi uj ui
    omega
  have all : (C.biUnion A).card ≤ C.card := by
    simpa using (card_biUnion_le (s := C) (t := A)).trans (sum_le_sum each)
  let T := vertices w \ C.biUnion id
  have fresh : (A T).card ≤ T.card := by
    apply card_le_card_of_injOn (fun i => w.atV (i+1)) (fun _ h => (mem_filter.mp h).2)
    intro i hi j hj h
    have mi := (mem_missing.mp (mem_filter.mp hi).1).1
    have mj := (mem_missing.mp (mem_filter.mp hj).1).1
    have sh : Short (arcs G) x y n := by
      intro m u
      have z := walk_bound (H := G) (fun _ _ e => mem_arcs.mp e) u
      rw [eq] at z
      exact ENat.natCast_le_natCast.mp z
    exact Nat.succ.inj (w.inj (Subset.refl _) sh mi mj h)
  have cover : missing H w ⊆ C.biUnion A ∪ A T := by
    intro i hi
    by_cases h : w.atV (i+1) ∈ C.biUnion id
    · obtain ⟨S,hS,mem⟩ := mem_biUnion.mp h
      exact mem_union_left _ (mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨hi,mem⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,mem_sdiff.mpr
      ⟨mem_vertices w _ (mem_missing.mp hi).1,h⟩⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add all fresh))

theorem add_walk (sub : H ≤ G) (eq : G.edist x y = n) (w : Walk (arcs G) x y n) :
    ∃ J : SimpleGraph V, H ≤ J ∧ J ≤ G ∧
      J.edgeSet.ncard ≤ H.edgeSet.ncard + (missing H w).card ∧ ExactClass G J (vertices w) := by
  classical
  let S := (fun i => s(w.atV i,w.atV (i+1))) '' (missing H w : Set ℕ)
  let J := H ⊔ (G ⊓ SimpleGraph.fromEdgeSet S)
  have steps (i) (hi : i < n) : J.Adj (w.atV i) (w.atV (i+1)) := by
    by_cases h : H.Adj (w.atV i) (w.atV (i+1))
    · exact Or.inl h
    have e := mem_arcs.mp (w.step i hi)
    exact Or.inr ⟨e,(SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨i,mem_missing.mpr ⟨hi,h⟩,rfl⟩,e.ne⟩⟩
  have seg (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n) :
      J.edist (w.atV i) (w.atV j) ≤ G.edist (w.atV i) (w.atV j) := by
    rw [segment_distance eq w ij jn]
    let z : Walk (arcs J) (w.atV i) (w.atV j) (j-i) :=
      ⟨fun k => w.atV (i+k),rfl,congrArg w.atV (Nat.add_sub_of_le ij),
        fun k hk => mem_arcs.mpr (steps _ (by omega))⟩
    exact walk_bound (H := J) (fun _ _ h => mem_arcs.mp h) z
  refine ⟨J,le_sup_left,sup_le sub inf_le_left,?_,?_⟩
  · have incl : (G ⊓ SimpleGraph.fromEdgeSet S).edgeSet ⊆ S := by
      apply Set.Subset.trans (SimpleGraph.edgeSet_mono (show G ⊓ SimpleGraph.fromEdgeSet S ≤
        SimpleGraph.fromEdgeSet S from inf_le_right))
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    unfold J
    rw [SimpleGraph.edgeSet_sup]
    apply (Set.ncard_union_le _ _).trans
    apply Nat.add_le_add_left
    apply (Set.ncard_le_ncard incl).trans
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_image_le
  intro u hu v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  rcases le_total i j with a|a
  · exact seg i j a (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [SimpleGraph.edist_comm,SimpleGraph.edist_comm (G := G)]
  exact seg j i a (Nat.le_of_lt_succ (mem_range.mp hi))
end Better.Balls

namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V]

/-- For each new route only its first contact with an earlier route can
introduce a missing incoming edge to that earlier route. This directly
gives linear size for p² ≤ n without invoking CE06. -/
theorem small_pairs (G : SimpleGraph V) (P : Finset (V × V)) :
    ∃ H ≤ G, (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
      H.edgeSet.ncard ≤ Fintype.card V + P.card^2 := by
  classical
  have build (T : Finset (V × V)) :
      ∃ (H : SimpleGraph V) (C : Finset (Finset V)), H ≤ G ∧ C.card ≤ T.card ∧
        (∀ S ∈ C, ExactClass G H S) ∧ (∀ p ∈ T, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
        H.edgeSet.ncard ≤ (C.biUnion id).card + T.card^2 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨⊥,∅,by simp⟩
    | @insert p T pnew ih =>
      obtain ⟨H,C,sub,cnt,cl,dist,bound⟩ := ih
      rw [card_insert_of_notMem pnew]
      by_cases hr : G.Reachable p.1 p.2
      case neg =>
        refine ⟨H,C,sub,by omega,cl,?_,bound.trans (Nat.add_le_add_left
          (Nat.pow_le_pow_left (Nat.le_succ _) _) _)⟩
        intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · refine le_antisymm ?_ (SimpleGraph.edist_anti sub)
          rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
          exact le_top
        exact dist q hq
      obtain ⟨u,e⟩ := hr.exists_walk_length_eq_edist
      obtain ⟨w,opt⟩ := least_missing H e.symm
      obtain ⟨J,le,js,cost,iso⟩ := add_walk sub e.symm w
      have changeCount := growth_bound sub e.symm w opt C cl
      refine ⟨J,insert (vertices w) C,js,(card_insert_le _ _).trans (by omega),?_,?_,?_⟩
      · intro S hS
        rcases mem_insert.mp hS with rfl|m
        · exact iso
        exact fun x hx y hy => (SimpleGraph.edist_anti le).trans (cl S m x hx y hy)
      · intro q hq
        refine le_antisymm ?_ (SimpleGraph.edist_anti js)
        rcases mem_insert.mp hq with rfl|m
        · apply iso
          · simpa only [w.first] using mem_vertices w 0 (Nat.zero_le _)
          · simpa only [w.last] using mem_vertices w _ le_rfl
        exact (SimpleGraph.edist_anti le).trans (dist q m).le
      · rw [biUnion_insert]
        have ueq := card_sdiff_add_card_eq_card
          (show C.biUnion id ⊆ vertices w ∪ C.biUnion id from subset_union_right)
        rw [union_sdiff_right] at ueq
        simp only [id_eq]
        nlinarith
  obtain ⟨H,C,sub,_,_,dist,bound⟩ := build P
  exact ⟨H,sub,dist,bound.trans (Nat.add_le_add_right (card_le_univ _) _)⟩

universe u
theorem budget_one (b : ℕ) : Budget.{u} 2 1 b := by
  intro W inst G P hp _
  obtain ⟨H,sub,pres,cost⟩ := small_pairs G P
  refine ⟨H,sub,pres,?_⟩
  simp only [one_pow,mul_one] at hp
  omega
end Better.Balls
