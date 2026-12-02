import OnlineReachabilityPreservers.FullSevenLinkedCleaning
import OnlineReachabilityPreservers.HalfSixComparisonTriangles

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem fullSevenLink_reverse_of_no_triangle {I V : Type*} [DecidableEq V]
    {rows : I → List V} (triangleFree : NoDirectedComparisonTriangle rows) {i : I} {x y : V}
    (link : fullSevenPathLink rows i x y) : ∃ row, Before rows row y x := by
  rcases link.2 with reverse | ⟨_,_,_,route⟩
  · exact reverse
  · exact (triangleFree link.1 route.into_return route.cross.step).elim

private theorem fullSeven_link_edge_steps_of_no_triangle {I V : Type*} [LinearOrder V] [Fintype V]
    {rows : I → List V} (triangleFree : NoDirectedComparisonTriangle rows) {i : I} {x y : V}
    (edge : Edge (fullSevenPathLinkGraph rows i) x y) :
    (x ∈ rows i ∧ y ∈ rows i) ∧ (∃ a, Before rows a x y) ∧ (∃ b, Before rows b y x) := by
  rcases fullSevenPathLinkGraph_edge.mp edge with forward | backward
  · exact ⟨⟨forward.1.1,forward.1.2.1⟩,⟨i,forward.1⟩,fullSevenLink_reverse_of_no_triangle triangleFree forward⟩
  · exact ⟨⟨backward.1.2.1,backward.1.1⟩,fullSevenLink_reverse_of_no_triangle triangleFree backward,⟨i,backward.1⟩⟩

/-- When directed comparison triangles are absent, the protected links
on each row are a matching. Their components contain at most two vertices. -/
theorem fullSevenPathLinkComponent_card_le_two_of_no_comparison_triangle {I V : Type*}
    [LinearOrder V] [Fintype V] {rows : I → List V} (triangleFree : NoDirectedComparisonTriangle rows)
    (i : I) (x : V) : (fullSevenPathLinkComponent rows i x).card ≤ 2 := by
  let G := fullSevenPathLinkGraph rows i
  have unique {a y z : V} (first : Edge G a y) (second : Edge G a z) : y=z := by
    obtain ⟨⟨_,listedY⟩,⟨_,ay⟩,⟨_,ya⟩⟩ := fullSeven_link_edge_steps_of_no_triangle triangleFree first
    obtain ⟨⟨_,listedZ⟩,⟨_,az⟩,⟨_,za⟩⟩ := fullSeven_link_edge_steps_of_no_triangle triangleFree second
    by_contra different
    rcases listBefore_total listedY listedZ different with yz | zy
    · exact triangleFree yz za ay
    · exact triangleFree zy ya az
  have symmetric {a b : V} (edge : Edge G a b) : Edge G b a :=
    fullSevenPathLinkGraph_edge.mpr (fullSevenPathLinkGraph_edge.mp edge).symm
  have within {y : V} (walk : Reach G x y) : y=x ∨ Edge G x y := by
    induction walk with
    | refl => exact Or.inl rfl
    | tail _ step earlier =>
      rcases earlier with rfl | near
      · exact Or.inr step
      · exact Or.inl (unique (symmetric near) step).symm
  let neighbors := (univ : Finset V).filter (Edge G x)
  have atMostOne : neighbors.card≤1 := Finset.card_le_one_iff.mpr fun hy hz =>
    unique (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have inside : fullSevenPathLinkComponent rows i x ⊆ insert x neighbors := by
    intro y member
    have reach := (componentLabel_eq.mp (mem_filter.mp member).2).2
    rcases within reach with rfl | near
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,near⟩)
  exact (card_le_card inside).trans ((card_insert_le _ _).trans (by omega))

/-- When directed comparison triangles are absent, packing the protected
groups keeps a quarter of the original mass at full cutoff seven. -/
theorem regularization_list_frozen_full_seven_of_no_comparison_triangle {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) (triangleFree : NoDirectedComparisonTriangle rows)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (rows i).length) (long : p≤∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤4*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_path_link_components rows simple free hn hp dense long ?_
  dsimp only
  intro i x _
  exact (fullSevenPathLinkComponent_card_le_two_of_no_comparison_triangle triangleFree i x).trans
    ((Nat.le_div_iff_mul_le hp).mpr (by omega))

/-- The same matching of protected links gives a distinct nonempty
full-seven witness for distinct nonempty input. -/
theorem regularization_literal_frozen_full_seven_of_no_comparison_triangle {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (nonempty : ∀ i, rows i≠[]) (simple : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) (triangleFree : NoDirectedComparisonTriangle rows)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M≤8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  have long : p≤∑ i, (rows i).length := calc
    _ = ∑ _ : Fin p, 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => List.length_pos_of_ne_nil (nonempty i)
  refine regularization_list_frozen_full_seven_distinct_of_path_link_components
    rows distinct nonempty simple free hn hp dense ?_
  dsimp only
  intro i x _
  exact (fullSevenPathLinkComponent_card_le_two_of_no_comparison_triangle triangleFree i x).trans
    ((Nat.le_div_iff_mul_le hp).mpr (by omega))

end OnlineReachabilityPreservers
