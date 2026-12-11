import OnlineReachabilityPreservers.HalfSixRowEndpointOrder

/-! Two ranks on each row suffice to detect dangerous pairs of pieces. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}

/-- The comparison y → z is an arc of a transitive triangle, with the
arrival inequality relevant to its position in a split half-six bridge. -/
def RowArcStart (rows : I → List V) (P : I) (z y : V) : Prop :=
  Before rows P y z ∧ ∃ (R S : I) (t : V), P ≠ R ∧ P ≠ S ∧
    ((Before rows R y t ∧ Before rows S z t ∧ R < S) ∨
     (Before rows R t y ∧ Before rows S t z ∧ P < R))

/-- A return from z ending earlier on the row, with closing row before P. -/
def RowEarlyStart (rows : I → List V) (P : I) (z y : V) : Prop :=
  Before rows P y z ∧ ∃ (B C : I) (u : V), P ≠ B ∧ P ≠ C ∧
    Before rows B z u ∧ Before rows C u y ∧ C < P

open scoped Classical in
noncomputable def rowStartRank (paths : I → List V) (P : I) (starts : V → Prop) : ℕ :=
  ((paths P).toFinset.filter starts).sup (paths P).idxOf

omit [LinearOrder I] in
theorem rowStartRank_le {P : I} (starts : V → Prop) {x : V} (on : x ∈ rows P)
    (bound : ∀ y, starts y → ¬ Before rows P x y) :
    rowStartRank rows P starts ≤ (rows P).idxOf x := by
  classical
  apply Finset.sup_le
  intro y hy
  exact le_of_not_gt fun lt => bound y (mem_filter.mp hy).2
    ⟨on,List.mem_toFinset.mp (mem_filter.mp hy).1,lt⟩

omit [LinearOrder I] in
theorem le_rowStartRank {P : I} (starts : V → Prop) {x : V} (on : x ∈ rows P) (hit : starts x) :
    (rows P).idxOf x ≤ rowStartRank rows P starts := by
  classical
  exact le_sup (f := (rows P).idxOf) (mem_filter.mpr ⟨List.mem_toFinset.mpr on,hit⟩)

/-- Any external return to the row bounds the arc-start score from above. -/
theorem rowArcStart_bound (free : HalfBridgeFree (Before rows) 5)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    {P B C : I} {x z u : V} (on : x ∈ rows P) (pb : P ≠ B) (pc : P ≠ C)
    (zu : Before rows B z u) (ux : Before rows C u x) :
    rowStartRank rows P (RowArcStart rows P z) ≤ (rows P).idxOf x := by
  apply rowStartRank_le _ on
  rintro y ⟨yz,R,S,t,pr,ps,⟨yt,zt,lt⟩ | ⟨ty,tz,lt⟩⟩ xy
  · have eq := halfSix_first_arc_shared_return free (fun {_ _ _ _} => unique)
      xy yz pb pc pr ps zu ux yt zt lt
    subst S
    exact safe P z B ⟨C,R,x,y,u,t,pb,pc,pr,xy,yz,zu,ux,yt,zt,lt⟩
  · exact halfSix_second_arc_no_shared_return free (fun {_ _ _ _} => unique)
      xy yz pb pc pr ps zu ux ty tz lt

/-- This also applies when the external detour ends before its start
on the row, which allows nested pieces. -/
theorem rowEarlyStart_bound (free : HalfBridgeFree (Before rows) 5)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    {P R S : I} {x z t : V} (on : x ∈ rows P) (pr : P ≠ R) (ps : P ≠ S)
    (xt : Before rows R x t) (tz : Before rows S t z) :
    rowStartRank rows P (RowEarlyStart rows P z) ≤ (rows P).idxOf x := by
  apply rowStartRank_le _ on
  rintro y ⟨yz,B,C,u,pb,pc,zu,uy,lt⟩ xy
  exact halfSix_river_no_inner_return free (fun {_ _ _ _} => unique)
    xy yz pb pc pr ps zu uy xt tz lt

/-- A piece cannot have its endpoint scores enclose the positions of
both endpoints of a step on a different piece of the same row. -/
def RowScoreSeparated {J : Type*} (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (starts : (I → List V) → I → V → V → Prop) : Prop :=
  ∀ ⦃i j : J⦄ ⦃x y z w : V⦄, i ≠ j → parent i = parent j →
    Before pieces i x y → Before pieces j z w →
    ∀ a ∈ [z,w], ∀ b ∈ [z,w],
      rowStartRank paths (parent i) (starts paths (parent i) a) ≤ (paths (parent i)).idxOf x →
      (paths (parent i)).idxOf y ≤ rowStartRank paths (parent i) (starts paths (parent i) b) → False

/-- Joint separation of the two scores works for interleaved as well as
contiguous pieces. In particular there is no separate nested-return premise. -/
theorem halfSixFree_of_row_scores {J : Type*} [LinearOrder J]
    {pieces : J → List V} (parent : J → I) (mono : Monotone parent)
    (steps : ∀ {i x y}, Before pieces i x y → Before rows (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (arc : RowScoreSeparated rows pieces parent RowArcStart)
    (river : RowScoreSeparated rows pieces parent RowEarlyStart) :
    HalfBridgeFree (Before pieces) 6 := by
  have together {i j q : J} {x y : V} (_ : parent i = parent j) (diff : parent i ≠ parent q)
      (xy : Before rows (parent i) x y) (yx : Before pieces q y x)
      (_ : x ∈ pieces i) (_ : y ∈ pieces j) : i = j :=
    (listBefore_ne xy (unique diff xy.1 (steps yx).2.1 xy.2.1 (steps yx).1)).elim
  intro k small b earlier
  by_cases short : k ≤ 3
  · let old := listBridge_after_opposite_safe_split_through_five parent (fun {_ _ _} => steps)
      (fun {_ _ _} => disjoint) (fun _ {_ _ _ _} ne f g => listBefore_ne f
        (unique ne f.1 g.1 f.2.1 g.2.1)) (fun _ {_ _ _ _ _} => together) short b
    exact free small old ((mono earlier.le).lt_of_ne (old.river_ne_arc _).symm)
  have size : k = 4 := by omega
  subst k
  have five : HalfBridgeFree (Before rows) 5 := fun _ h => free (by omega)
  let p := parent ∘ b.arc
  let v := b.vertex
  have adj {i j : J} {x : V} (ne : i ≠ j) (a : x ∈ pieces i) (c : x ∈ pieces j) :
      parent i ≠ parent j := fun eq => disjoint ne eq a c
  have diff (i j : Fin 5) (h : i ≠ j) := b.distinctArcs.ne h
  have e0 : Before pieces (b.arc 0) (v 0) (v 1) := b.arcStep 0
  have e1 : Before pieces (b.arc 1) (v 1) (v 2) := b.arcStep 1
  have e2 : Before pieces (b.arc 2) (v 2) (v 3) := b.arcStep 2
  have e3 : Before pieces (b.arc 3) (v 3) (v 4) := b.arcStep 3
  have e4 : Before pieces (b.arc 4) (v 4) (v 5) := b.arcStep 4
  have er : Before pieces b.river (v 0) (v 5) := b.riverStep
  have a01 : p 0 ≠ p 1 := adj (diff 0 1 (by decide)) e0.2.1 e1.1
  have a12 : p 1 ≠ p 2 := adj (diff 1 2 (by decide)) e1.2.1 e2.1
  have a23 : p 2 ≠ p 3 := adj (diff 2 3 (by decide)) e2.2.1 e3.1
  have a34 : p 3 ≠ p 4 := adj (diff 3 4 (by decide)) e3.2.1 e4.1
  have a4r : p 4 ≠ parent b.river := adj (b.river_ne_arc 4).symm e4.2.1 er.2.1
  have ar0 : parent b.river ≠ p 0 := adj (b.river_ne_arc 0) er.1 e0.1
  have early : p 4 < parent b.river := (mono earlier.le).lt_of_ne a4r
  have lastCase (eq : parent b.river = p 2) : False := by
    have r3 : parent b.river ≠ p 3 := eq ▸ a23
    have r1 : parent b.river ≠ p 1 := eq ▸ a12.symm
    have on : v 3 ∈ rows (parent b.river) := by rw [eq]; exact (steps e2).2.1
    have yw : Before rows (parent b.river) (v 5) (v 3) := by
      rcases listBefore_total (paths := rows) (i := parent b.river) (steps er).2.1 on
        (b.distinctVertices.ne (by decide : (5 : Fin 6) ≠ 3)) with h | h
      · exact h
      exact (free (by decide) (threeListBridge a34 r3 a4r.symm (steps e3) (steps e4) h) early).elim
    exact river (b.river_ne_arc 2) eq er e2 (v 2) (by simp) (v 3) (by simp)
      (rowEarlyStart_bound five (fun {_ _ _ _} => unique) (steps er).1 ar0 r1 (steps e0) (steps e1))
      (le_rowStartRank _ yw.1 ⟨yw,p 3,p 4,v 4,r3,a4r.symm,steps e3,steps e4,early⟩)
  rcases halfSix_full_three_corners_or_nested_river_of_opposite_safe_split parent mono
      (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together)
      free b earlier with ⟨old,h | h | h⟩ | h
  · have eq : p 3 = p 0 := h.1.symm
    have r1 : p 3 ≠ p 1 := eq ▸ a01
    have rr : p 3 ≠ parent b.river := eq ▸ ar0.symm
    have yz : Before rows (p 3) (v 4) (v 0) := by
      rw [eq]
      have hstep : Before rows (old.arc 0) (old.vertex 0) (old.vertex 1) := old.arcStep 0
      rw [h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2] at hstep
      exact hstep
    exact arc (diff 3 0 (by decide)) eq e3 e0 (v 1) (by simp) (v 0) (by simp)
      (rowArcStart_bound five (fun {_ _ _ _} => unique) safe (steps e3).1 r1 a23.symm (steps e1) (steps e2))
      (le_rowStartRank _ yz.1 ⟨yz,p 4,parent b.river,v 5,a34,rr,.inl ⟨steps e4,steps er,early⟩⟩)
  · have eq : p 4 = p 1 := h.1.symm
    have r2 : p 4 ≠ p 2 := eq ▸ a12
    have r0 : p 4 ≠ p 0 := eq ▸ a01.symm
    have yz : Before rows (p 4) (v 5) (v 1) := by
      rw [eq]
      have hstep : Before rows (old.arc 1) (old.vertex 1) (old.vertex 2) := old.arcStep 1
      rw [h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2] at hstep
      exact hstep
    exact arc (diff 4 1 (by decide)) eq e4 e1 (v 2) (by simp) (v 1) (by simp)
      (rowArcStart_bound five (fun {_ _ _ _} => unique) safe (steps e4).1 r2 a34.symm (steps e2) (steps e3))
      (le_rowStartRank _ yz.1 ⟨yz,parent b.river,p 0,v 0,a4r,r0,.inr ⟨steps er,steps e0,early⟩⟩)
  · exact lastCase h.1.symm
  · exact lastCase h.1.symm

/-- A score can use its own monotone block numbering on each row.
One incidence of another piece in a score block is harmless. -/
def RowScoreBlockTest {J : Type*} (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (starts : (I → List V) → I → V → V → Prop) : Prop :=
  ∃ (block : I → ℕ → ℕ) (tag : J → ℕ), (∀ P, Monotone (block P)) ∧
    (∀ j z, z ∈ pieces j →
      block (parent j) (rowStartRank paths (parent j) (starts paths (parent j) z)) = tag j) ∧
    ∀ ⦃i j : J⦄, i ≠ j → parent i = parent j →
      ∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces i →
      block (parent i) ((paths (parent i)).idxOf x) = tag j →
      block (parent i) ((paths (parent i)).idxOf y) = tag j → x = y

omit [LinearOrder I] in
theorem RowScoreBlockTest.separated {J : Type*} {pieces : J → List V} {parent : J → I}
    {starts : (I → List V) → I → V → V → Prop}
    (test : RowScoreBlockTest rows pieces parent starts)
    (steps : ∀ {i x y}, Before pieces i x y → Before rows (parent i) x y) :
    RowScoreSeparated rows pieces parent starts := by
  obtain ⟨block,tag,mono,pack,one⟩ := test
  intro i j x y z w apart same xy zw a ha b hb left right
  have on {v} (hv : v ∈ [z,w]) : v ∈ pieces j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact zw.1
    · exact zw.2.1
  have hit {v} (hv : v ∈ [z,w]) :
      block (parent i) (rowStartRank rows (parent i) (starts rows (parent i) v)) = tag j := by
    rw [same]
    exact pack j v (on hv)
  have lo := mono (parent i) left
  have hi := mono (parent i) right
  rw [hit ha] at lo
  rw [hit hb] at hi
  have mid := mono (parent i) (steps xy).2.2.le
  exact listBefore_ne xy (one apart same xy.1 xy.2.1
    (le_antisymm (mid.trans hi) lo) (le_antisymm hi (lo.trans mid)))

/-- The two tests may use different block widths and different tags. -/
theorem halfSixFree_of_row_score_blocks {J : Type*} [LinearOrder J]
    {pieces : J → List V} (parent : J → I) (mono : Monotone parent)
    (steps : ∀ {i x y}, Before pieces i x y → Before rows (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (arc : RowScoreBlockTest rows pieces parent RowArcStart)
    (river : RowScoreBlockTest rows pieces parent RowEarlyStart) :
    HalfBridgeFree (Before pieces) 6 :=
  halfSixFree_of_row_scores parent mono (fun {_ _ _} => steps) (fun {_ _ _} => disjoint)
    free (fun {_ _ _ _} => unique) safe (arc.separated (fun {_ _ _} => steps))
      (river.separated (fun {_ _ _} => steps))

end OnlineReachabilityPreservers
