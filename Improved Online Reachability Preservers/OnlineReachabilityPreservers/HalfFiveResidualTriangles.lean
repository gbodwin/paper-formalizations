import OnlineReachabilityPreservers.HalfFiveDegreeTwoRowOppositeCleaning

/-! Residual row edges either give a consecutive opposite link or belong
to a triangle created by three common labels of the same row pair. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

/-- If opposing endpoints are not consecutive among shared labels, an
intermediate shared label gives a residual triangle on the same row. -/
theorem unmarkedRowOppositeGraph_link_or_triangle {V : Type*} [LinearOrder V] {p : ℕ}
    (rows : Fin p → List V) (marked : Fin p → V → Option (Fin p))
    (free : HalfBridgeFree (Before rows) 2) (matched : MarkedOppositeCohorts rows marked)
    {i : Fin p} {x y : V} (edge : (unmarkedRowOppositeGraph rows marked i).Adj x y) :
    (oppositeLinkGraphOfHalfTwo rows free).Adj x y ∨
      ∃ z, (unmarkedRowOppositeGraph rows marked i).Adj x z ∧
        (unmarkedRowOppositeGraph rows marked i).Adj y z := by
  let G := unmarkedRowOppositeGraph rows marked i
  have direct {u v : V} {j : Fin p} (forward : Before rows i u v)
      (reverse : Before rows j v u) (noneU : marked i u = none) (noneV : marked i v = none) :
      (oppositeLinkGraphOfHalfTwo rows free).Adj u v ∨ ∃ z, G.Adj u z ∧ G.Adj v z := by
    have distinct : i ≠ j := fun eq => lt_asymm forward.2.2 (eq ▸ reverse.2.2)
    by_cases between : ∃ z, Before rows i u z ∧ Before rows i z v ∧ z ∈ rows j
    · obtain ⟨z,uz,zv,shared⟩ := between
      have zu : Before rows j z u := by
        rcases listBefore_total shared reverse.2.1 (listBefore_ne uz).symm with right | parallel
        · exact right
        · exact (no_parallel_list_steps free (by decide) distinct uz parallel).elim
      have vz : Before rows j v z := by
        rcases listBefore_total reverse.1 shared (listBefore_ne zv).symm with right | parallel
        · exact right
        · exact (no_parallel_list_steps free (by decide) distinct zv parallel).elim
      have noneZ : marked i z = none := by
        rcases matched uz zu with ⟨_,noZ,_,_⟩ | ⟨yes,_,_,_⟩
        · exact noZ
        · simp [noneU] at yes
      exact Or.inr ⟨z,⟨⟨j,Or.inl ⟨uz,zu⟩⟩,noneU,noneZ⟩,
        ⟨⟨j,Or.inr ⟨vz,zv⟩⟩,noneV,noneZ⟩⟩
    · exact Or.inl ⟨i,j,distinct,forward,reverse,between⟩
  obtain ⟨⟨j,fwd | rev⟩,noneX,noneY⟩ := edge
  · exact direct fwd.1 fwd.2 noneX noneY
  · exact (direct rev.2 rev.1 noneY noneX).imp SimpleGraph.Adj.symm
      (fun ⟨z,yz,xz⟩ => ⟨z,xz,yz⟩)

/-- In a triangle-free residual row graph, half-five exclusion of the
original paths rules out every residual cycle of length at most five. -/
theorem residual_triangle_free_row_cycle_length_gt_five {V : Type*} [LinearOrder V] {p : ℕ}
    (rows : Fin p → List V) (marked : Fin p → V → Option (Fin p))
    (free : HalfBridgeFree (Before rows) 5) (matched : MarkedOppositeCohorts rows marked)
    (i : Fin p) (triangleFree : ∀ {x y z},
      (unmarkedRowOppositeGraph rows marked i).Adj x y →
      (unmarkedRowOppositeGraph rows marked i).Adj x z →
      (unmarkedRowOppositeGraph rows marked i).Adj y z → False)
    {x : V} (walk : (unmarkedRowOppositeGraph rows marked i).Walk x x) (cycle : walk.IsCycle) :
    5 < walk.length := by
  let two : HalfBridgeFree (Before rows) 2 := fun _ h => free (h.trans (by decide))
  have inclusion : unmarkedRowOppositeGraph rows marked i ≤ oppositeLinkGraphOfHalfTwo rows two := by
    intro u v edge
    rcases unmarkedRowOppositeGraph_link_or_triangle rows marked two matched edge with link | ⟨_,uz,vz⟩
    · exact link
    · exact (triangleFree edge uz vz).elim
  have longer := halfFive_oppositeLinkGraph_cycle_length_gt_five free (walk.mapLe inclusion)
    (cycle.mapLe inclusion)
  rwa [Walk.length_mapLe] at longer

end OnlineReachabilityPreservers
