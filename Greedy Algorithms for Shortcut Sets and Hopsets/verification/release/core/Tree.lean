import StartScan
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints Pre Cache E Cmd
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k i : ℕ} {f : Flow (graph c) k i} {m t u : Mem} {x y : Node c}

structure Tree (f : Flow (graph c) k i) (m : Mem) (s : Node c → ℕ) : Prop extends DataOK f m where
  price : f.PriceCertificate (fun j => D c m j)
  low : ∀ j, s j < dim c
  back : ∀ y, y ≠ .source → ∃ x, predAt c m y = loc x ∧ s x < s y ∧
    f.residual x y ∧ (D c m x : ℤ) + W c x y = D c m y

theorem tree_of_scans (ac : Acyclic (graph c)) (hi : i < k) (opt : f.IsMinCost)
    (g : Good f m) (d : ℕ → Node c → ℕ)
    (h : Sweeps f.residual (W c) (dim c) .source d) (eq : d (dim c-1) = D c m) :
    ∃ s, Tree f m s := by
  have hw := fun x y e => (unit_cost ac (f:=f) x y e).2
  have cy : NonnegativeCycles f.residual (W c) := cycles ac opt
  have conn := connected ac f hi
  have ineq := h.constraints hw cy conn (f.residual_irreflexive ac)
  rw [eq] at ineq
  have fin (j : Node c) : D c m j < 4*dim c := by
    obtain ⟨p,hp⟩ := conn j
    obtain ⟨q,hq,sq,_⟩ := no_heavier_path _ _ cy p hp
    have l := sq.length_lt
    rw [card_dim] at l
    rw [← eq]
    exact (h.path_le hw q hq 0 (by omega) (by rw [h.initial];omega)).2
  obtain ⟨σ,pred⟩ := g.stamps
  let S := fun x => Finset.univ.filter fun y => σ y < σ x
  refine ⟨fun j => (S j).card,g.toDataOK,f.priceCertificate_of_residual_constraints ac _ ineq,
    fun j => ?_,fun y ne => ?_⟩
  · rw [← card_dim,← Finset.card_univ]
    apply Finset.card_lt_card
    exact ⟨Finset.subset_univ _,fun sub => by have bad := sub (Finset.mem_univ j);simp [S] at bad⟩
  obtain ⟨x,e,r,_,l⟩ := pred y ne (fin y)
  have ub := ineq x y r
  obtain ⟨tight,lt⟩ := l.resolve_left (not_lt.mpr ub)
  refine ⟨x,e,Finset.card_lt_card ?_,r,tight⟩
  refine ⟨fun j e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp e).2 lt⟩,?_⟩
  intro sub
  have bad := sub (show x ∈ S y by simp [S,lt])
  simp [S] at bad

theorem found (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (hk : k ≤ c.n)
    (hi : i < k) (opt : f.IsMinCost) (b : DataOK f m) : ∃ s, Tree f (act c search m) s := by
  obtain ⟨g,init⟩ := initial_scan hn b
  obtain ⟨last,d,h,eq⟩ := sweep_run ok hn ac hk opt g init
  rw [search,seq_act]
  exact tree_of_scans ac hi opt last d h eq
end ShortcutRAM.Dense
