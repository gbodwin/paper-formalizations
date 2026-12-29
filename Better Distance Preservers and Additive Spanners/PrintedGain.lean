import PrintedEnds
namespace Better.Balls.Track
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q Z : ℕ}
    {I : Initial G H a b D E K F Q Z} {x y : V} {n : ℕ}
    {P : Ledger V} (t : Track I x y n) {q s : Piece V}

theorem before_mono (rev : Bool) (le : rankAt rev n q ≤ rankAt rev n s) :
    t.beforeAt rev q ⊆ t.beforeAt rev s := by
  intro u hu
  exact mem_filter.mpr ⟨(mem_filter.mp hu).1,lt_of_lt_of_le (mem_filter.mp hu).2 le⟩

theorem end_subset (rev : Bool) (high : quota b Z D ≤ I.massOf (t.beforeAt rev q)) :
    t.endSet rev ⊆ (t.beforeAt rev q).filter
      (fun s => I.massOf (t.beforeAt rev s) < quota b Z D) := by
  intro s hs
  have low := t.end_low rev hs
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hs).1,?_⟩,low⟩
  by_contra! le
  exact not_lt_of_ge (high.trans (I.mass_mono (t.before_mono rev le))) low

theorem left_subset (hq : q ∈ t.Q) (high : quota b Z D ≤ I.massOf (t.prior q)) :
    t.endSet false ⊆ t.pre q := by
  intro s hs
  rw [← t.before_left hq] at high
  have p := t.end_subset false high hs
  rw [mem_filter,t.before_left hq,t.before_left (mem_filter.mp hs).1] at p
  exact mem_filter.mpr p

theorem right_subset (hq : q ∈ t.Q) (high : quota b Z D ≤ I.massOf (t.later q)) :
    t.endSet true ⊆ t.suf q := by
  intro s hs
  rw [← t.before_right hq] at high
  have p := t.end_subset true high hs
  rw [mem_filter,t.before_right hq,t.before_right (mem_filter.mp hs).1] at p
  exact mem_filter.mpr p

/-- The two actual ends of one purchase are common to *all* its charged clusters.
The chosen fresh side may depend on the charged cluster. -/
theorem printed_twenty_two [DecidableEq V] (hb : 0 < b) (hz : 0 < Z) (hq : q ∈ t.Q)
    (fail : ¬Price G H P x y (n+allowance b D F)) :
    Disjoint ((t.endSet false).biUnion I.area) (I.score P q.center) ∨
    Disjoint ((t.endSet true).biUnion I.area) (I.score P q.center) := by
  by_cases ok : t.LeftOK P q
  · right
    have m := t.legal q hq
    have ab := m.nonempty
    have bn := m.bound
    have no : ¬t.RightOK P q := fun out =>
      fail (Price.add ok out (by unfold allowance;omega))
    have hi : quota b Z D ≤ I.massOf (t.later q) := by
      by_contra! low
      exact no (Price.add (.real (t.near_start hq (t.end_in hq)))
        (.real (t.depart hb hz hq low)) (by unfold reachCost;omega))
    apply disjoint_left.mpr
    intro z h
    obtain ⟨s,hs,zs⟩ := mem_biUnion.mp h
    exact (t.suffix_new hb hz hq no).2 s (t.right_subset hq hi hs) z zs
  left
  have hi : quota b Z D ≤ I.massOf (t.prior q) := by
    by_contra! low
    exact ok ((Price.real (t.approach hb hz hq low)).weaken (by unfold reachCost;omega))
  apply disjoint_left.mpr
  intro z h
  obtain ⟨s,hs,zs⟩ := mem_biUnion.mp h
  exact (t.prefix_new hb hz hq ok).2 s (t.left_subset hq hi hs) z zs

theorem printed_twenty_three [DecidableEq V] (P : Ledger V) (hq : q ∈ t.Q) :
    (t.endSet false).biUnion I.area ∪ (t.endSet true).biUnion I.area ⊆
    I.score (t.buy P) q.center := by
  intro z hz
  rcases mem_union.mp hz with h|h <;>
    obtain ⟨s,hs,m⟩ := mem_biUnion.mp h <;>
    exact t.lemma_twenty_three P hq (mem_filter.mp hs).1 m

theorem no_end_overlap (hb : 0 < b) (hz : 0 < Z)
    (fail : ¬Price G H P x y (n+allowance b D F)) :
    Disjoint (t.endSet false) (t.endSet true) := by
  classical
  apply disjoint_left.mpr
  intro q left right
  have hq := (mem_filter.mp left).1
  have hit : t.w.atV q.a ∈ I.score P q.center :=
    Initial.scored.mpr ⟨_,t.start_in hq,q.center,(t.legal q hq).selected,t.start_in hq,
      _,t.start_in hq,0,by simp,Price.zero⟩
  rcases t.printed_twenty_two hb hz hq fail with h|h
  · exact disjoint_left.mp h (mem_biUnion.mpr ⟨q,left,t.start_in hq⟩) hit
  exact disjoint_left.mp h (mem_biUnion.mpr ⟨q,right,t.start_in hq⟩) hit
end Better.Balls.Track
