import OnlineReachabilityPreservers.ShoreOverlap

/-! Apply the block distance test to the remaining repeated-parent case
of the half-six bridge classification. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings LastArc Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {L R : Plan n p} {S : Keys n p}

/-- List the six vertices in bridge order, starting at the source of
the river. This forces the external witnesses to be distinct as well. -/
def SixDistinct (w x y v z u : Fin n) :=
  ∃ t : Fin 6 → Fin n, Function.Injective t ∧ t 0 = y ∧ t 1 = v ∧ t 2 = u ∧
    t 3 = w ∧ t 4 = x ∧ t 5 = z

/-- Only these two uses of the distance estimates enter the split proof.
In the second case even the middle of the return belongs to the retained system. -/
structure Barrier (src rows : Family n p) (W : ℕ) : Prop where
  remote : ∀ ⦃i j a x y z⦄, Triangle rows i j a x y z →
    block src W i x < block src W i y
  conflict : ∀ ⦃i j a x y z b c u v w⦄, Triangle rows i j a x y z →
    Jump rows i v w b c u → SixDistinct w x y v z u → Step src rows W j y z → Step src rows W a x z →
    Step src rows W b v u → Step src rows W c u w →
    Before rows i y v → Before rows i w x →
    block src W i w = block src W i x → block src W i v = block src W i y → False

theorem Active.barrier (act : Active src rows W L R S)
    (base : Support src rows 6) (sub : ∀ i, (rows i).Sublist (src i))
    (one : Unique src) : Barrier src rows W := by
  refine ⟨fun _ _ _ _ _ _ e => act.remote base one e,?_⟩
  intro i j a x y z b c u v w tri ret _ _ _ _ _ yv wx
  obtain ⟨bc,bi,ci,vu,uw⟩ := ret
  exact act.conflict base one tri ((sub i).subset yv.2.1) ((sub i).subset wx.1)
    (show Jump src i v w b c u from ⟨bc,bi,ci,base.lift vu,base.lift uw⟩) yv wx

set_option maxHeartbeats 600000 in
theorem Barrier.split (act : Barrier src rows W) {J : Type*} [LinearOrder J]
    {pieces : J → List (Fin n)} (parent : J → Fin p)
    (base : Support src rows 6) (free : HalfBridgeFree (Before rows) 6)
    (mono : Monotone parent)
    (project : ∀ {i x y}, Before pieces i x y → Step src rows W (parent i) x y)
    (apart : ∀ {i j x y}, i ≠ j → parent i = parent j → x ∈ pieces i → y ∈ pieces j →
      block src W (parent i) x ≠ block src W (parent i) y) :
    HalfBridgeFree (Before pieces) 6 := by
  have steps {i x y} (s : Before pieces i x y) := (project s).1
  have unique := base.one
  have disjoint {i j x} (ne : i ≠ j) (eq : parent i = parent j)
      (a : x ∈ pieces i) (b : x ∈ pieces j) := apart ne eq a b rfl
  have together {i j q : J} {x y : Fin n} (_ : parent i = parent j) (diff : parent i ≠ parent q)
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
  let p := parent ∘ b.arc
  let v := b.vertex
  have adj {i j : J} {x : Fin n} (ne : i ≠ j) (a : x ∈ pieces i) (c : x ∈ pieces j) :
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
  have a34 : p 3 ≠ p 4 := adj (diff 3 4 (by decide)) e3.2.1 e4.1
  have a4r : p 4 ≠ parent b.river := adj (b.river_ne_arc 4).symm e4.2.1 er.2.1
  have ar0 : parent b.river ≠ p 0 := adj (b.river_ne_arc 0) er.1 e0.1
  rcases halfSix_full_three_corners_or_nested_river_of_opposite_safe_split parent mono
      (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together)
      free b earlier with ⟨old,h | h | h⟩ | h
  · have eq : p 3 = p 0 := h.1.symm
    have yz : Before rows (p 3) (v 4) (v 0) := by
      rw [eq]
      have hstep : Before rows (old.arc 0) (old.vertex 0) (old.vertex 1) := old.arcStep 0
      rw [h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2] at hstep
      exact hstep
    have tri : Triangle rows (p 3) (parent b.river) (p 4) (v 4) (v 0) (v 5) :=
      ⟨by rw [eq]; exact ar0.symm,a34.symm,a4r,yz,steps er,steps e4⟩
    have q : p 1 ≠ p 3 := by rw [eq]; exact a01.symm
    have r : p 2 ≠ p 3 := adj (diff 2 3 (by decide)) e2.2.1 e3.1
    have ret : Jump rows (p 3) (v 1) (v 3) (p 1) (p 2) (v 2) :=
      ⟨a12,q,r,steps e1,steps e2⟩
    have yv : Before rows (p 3) (v 0) (v 1) := by rw [eq]; exact steps e0
    apply act.conflict tri ret ⟨b.vertex,b.distinctVertices,rfl,rfl,rfl,rfl,rfl,rfl⟩
      (project er) (project e4) (project e1) (project e2) yv (steps e3)
    · exact (project e3).2
    rw [eq]
    exact (project e0).2.symm
  · have eq : p 4 = p 1 := h.1.symm
    have r0 : p 4 ≠ p 0 := eq ▸ a01.symm
    have yz : Before rows (p 4) (v 5) (v 1) := by
      rw [eq]
      have hstep : Before rows (old.arc 1) (old.vertex 1) (old.vertex 2) := old.arcStep 1
      rw [h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2] at hstep
      exact hstep
    have tri : Triangle rows (parent b.river) (p 4) (p 0) (v 0) (v 5) (v 1) :=
      ⟨a4r.symm,ar0.symm,r0.symm,steps er,yz,steps e0⟩
    exact (act.remote tri).ne (project er).2
  · have xz : Before rows (parent b.river) (v 0) (v 2) := by
      rw [← h.1]
      have f : Before rows old.river (old.vertex 0) (old.vertex 2) := old.riverStep
      rw [h.2.1,h.2.2.2.2.1,h.2.2.2.2.2] at f
      exact f
    have rp : parent b.river ≠ p 1 := by rw [← h.1];exact a12.symm
    have tri : Triangle rows (p 0) (p 1) (parent b.river) (v 0) (v 1) (v 2) :=
      ⟨a01,ar0,rp,steps e0,steps e1,xz⟩
    exact (act.remote tri).ne (project e0).2
  · obtain ⟨eq,lt,gt⟩ := h
    have a : block src W (p 2) (v 2) ≤ block src W (p 2) (v 0) :=
      Nat.div_le_div_right (base.lift lt).2.2.le
    have c : block src W (p 2) (v 5) ≤ block src W (p 2) (v 3) :=
      Nat.div_le_div_right (base.lift gt).2.2.le
    have same : block src W (p 2) (v 0) = block src W (p 2) (v 5) := by
      change p 2 = parent b.river at eq
      rw [eq]; exact (project er).2
    have same' : block src W (p 2) (v 2) = block src W (p 2) (v 3) := (project e2).2
    exact apart (b.river_ne_arc 2).symm eq e2.1 er.1 (a.antisymm (same.le.trans (c.trans same'.ge)))

theorem Barrier.legal (act : Barrier src rows W) (ss : ∀ i, (src i).Nodup) (base : Support src rows 6)
    (sub : ∀ i, (rows i).Sublist (src i)) :
    HalfBridgeFree (Before (marked src W (fun i => (rows i).toFinset))) 6 := by
  let T (i) := (rows i).toFinset
  have ok : HalfBridgeFree (Before rows) 6 :=
    localOrderAdmissible_of_sublist (half := true) ss sub base.free
  refine act.split (fun j => j.fst) base ok
    (block_parent_mono (fun i => (src i).toFinset) W) ?_ ?_
  · intro j x y step
    have l := mem_marked.mp step.1
    have r := mem_marked.mp step.2.1
    have orig : Before src j.fst x y :=
      (splitListPaths_disjointContiguousPieces src W).project ss
        (listBefore_of_sublist (paths := splitListPaths src W) (cut := marked src W T)
          (List.filter_sublist.nodup (ss j.fst)) List.filter_sublist step)
    exact ⟨(listBefore_sublist_iff (paths := src) (cut := rows) (ss j.fst) (sub j.fst)
      (List.mem_toFinset.mp l.2.2) (List.mem_toFinset.mp r.2.2)).mpr orig,
      l.2.1.trans r.2.1.symm⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ x y ne same a b
    change i = j at same
    subst j
    intro e
    apply ne
    exact congrArg (fun z => (⟨i,z⟩ : ListBlockIndex src W))
      (Fin.ext ((mem_marked.mp a).2.1.symm.trans (e.trans (mem_marked.mp b).2.1)))

theorem Active.split (act : Active src rows W L R S) {J : Type*} [LinearOrder J]
    {pieces : J → List (Fin n)} (parent : J → Fin p)
    (base : Support src rows 6) (sub : ∀ b, (rows b).Sublist (src b))
    (one : Unique src) (free : HalfBridgeFree (Before rows) 6)
    (mono : Monotone parent)
    (project : ∀ {i x y}, Before pieces i x y → Step src rows W (parent i) x y)
    (apart : ∀ {i j x y}, i ≠ j → parent i = parent j → x ∈ pieces i → y ∈ pieces j →
      block src W (parent i) x ≠ block src W (parent i) y) :
    HalfBridgeFree (Before pieces) 6 := by
  exact (act.barrier base sub one).split parent base free mono project apart

theorem Active.legal (act : Active src rows W L R S) (ss : ∀ i, (src i).Nodup) (base : Support src rows 6)
    (sub : ∀ i, (rows i).Sublist (src i)) (one : Unique src) :
    HalfBridgeFree (Before (marked src W (fun i => (rows i).toFinset))) 6 := by
  exact (act.barrier base sub one).legal ss base sub

end OnlineReachabilityPreservers.Shore
