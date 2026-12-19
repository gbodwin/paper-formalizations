import OnlineReachabilityPreservers.ShoreTurnSelection

/-! Local expansion with one fixed start. Keep all second comparisons
of the source, even on unmarked paths, and account for the direct
comparisons and the starting vertex in the same bound. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour HalfCrossing Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

theorem strong_local (ss : ∀ i, (src i).Nodup) (part : ∀ i, (rows i).Sublist (src i))
    (go : CanPlay (turnRole src rows W false) 4 i y)
    (xy : Before src i x y) (same : block src W i x = block src W i y) :
    StrongStep src i x y := by
  refine ⟨xy,?_⟩
  intro F G hf hg
  obtain ⟨v,w,j,k,u,eq,⟨jk,ji,ki,vu,uw⟩,_,on,gap,_,_,fj,fk,gu,gw⟩ := go F G hf hg
  change v = y at eq
  subst v
  refine ⟨j,k,u,w,jk,ji,ki,fj,fk,gu,gw,listBefore_of_sublist (ss j) (part j) vu,
    listBefore_of_sublist (ss k) (part k) uw,(part i).subset on,xy.1,?_⟩
  exact lt_of_not_ge fun le => gap.not_ge (same.ge.trans (Nat.div_le_div_right le))

open scoped Classical in
noncomputable def direct (src : Family n p) (x : Fin n) :=
  insert x (univ.filter fun z => ∃ i, Before src i x z)

open scoped Classical in
noncomputable def tails (src : Family n p) (t : Fin p × Fin n) :=
  univ.filter fun z => ∃ j, t.1 ≠ j ∧ Before src j t.2 z

theorem direct_clear (free : HalfBridgeFree (Before src) 6) (one : Unique src)
    (step : StrongStep src i x y) : Disjoint (direct src x) (tails src (i,y)) := by
  classical
  refine disjoint_left.mpr fun {z} hit on => ?_
  obtain ⟨j,ij,yz⟩ := (mem_filter.mp on).2
  change i ≠ j at ij
  change Before src j y z at yz
  rcases mem_insert.mp hit with rfl|d
  · exact listBefore_ne step.1 (one ij step.1.1 yz.2.1 step.1.2.1 yz.1)
  obtain ⟨a,xz⟩ := (mem_filter.mp d).2
  have ai : a ≠ i := by
    rintro rfl
    exact listBefore_ne yz (one ij step.1.2.1 yz.1 xz.2.1 yz.2.1)
  have aj : a ≠ j := by
    rintro rfl
    exact listBefore_ne step.1 (one ij step.1.1 xz.1 step.1.2.1 yz.1)
  exact no_forward_triangle free ij ai aj step.1 yz xz step.2 (.inl rfl)

theorem tail_room (free : HalfBridgeFree (Before src) 6) (one : Unique src)
    (T : Finset (Fin p × Fin n)) (strong : ∀ t ∈ T, StrongStep src t.1 x t.2) :
    (direct src x).card + ∑ t ∈ T, (tails src t).card ≤ n := by
  classical
  have sep : Set.PairwiseDisjoint (↑T) (tails src) := by
    intro t ht s hs ne
    refine disjoint_left.mpr fun {z} hz wz => ?_
    obtain ⟨j,tj,yz⟩ := (mem_filter.mp hz).2
    obtain ⟨a,sa,wz⟩ := (mem_filter.mp wz).2
    have e := strong_middle free (fun {_ _ _ _} ne a b c d => one ne a b c d) tj sa (strong t ht) yz (strong s hs) wz
    apply ne
    refine Prod.ext ?_ e
    by_contra diff
    have b := (strong t ht).1
    have c := (strong s hs).1
    exact listBefore_ne b (one diff b.1 c.1 b.2.1 (e.symm ▸ c.2.1))
  have apart : Disjoint (direct src x) (T.biUnion (tails src)) := by
    refine disjoint_left.mpr fun {z} on hz => ?_
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp hz
    exact disjoint_left.mp (direct_clear free one (strong t ht)) on h
  rw [← card_biUnion sep,← card_union_of_disjoint apart]
  simpa using card_le_univ (direct src x ∪ T.biUnion (tails src))

end OnlineReachabilityPreservers.Shore
