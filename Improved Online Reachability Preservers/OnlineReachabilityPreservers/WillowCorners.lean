import OnlineReachabilityPreservers.WillowPivot

/-! Check the three possible identifications against actual two-step links. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

/-- For an arc the second endpoint sends the two external steps.
For a river the first endpoint receives them. -/
def Separated {J : Type} (rows : Family n p) (pieces : J → List (Fin n)) (parent : J → Fin p) :=
  ∀ ⦃j k : J⦄ ⦃x y z w : Fin n⦄, j ≠ k → parent j = parent k →
    Before pieces j x y → Before pieces k z w →
    ∀ b : Bool, Link rows (parent j) (if b then w else z) x b →
      Start rows (parent j) (if b then z else w) y b → False

/-- Use the split classification as in halfSixFree_of_row_scores, but
keep the actual external links until after the two steps are identified. -/
theorem legal {J : Type} [LinearOrder J] {pieces : J → List (Fin n)}
    (parent : J → Fin p) (mono : Monotone parent)
    (steps : ∀ {i x y}, Before pieces i x y → Before rows (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (free : HalfBridgeFree (Before rows) 6) (unique : Unique rows)
    (sep : Separated rows pieces parent) :
    HalfBridgeFree (Before pieces) 6 := by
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
    exact sep (b.river_ne_arc 2) eq er e2 false
      ⟨(steps er).1,p 0,p 1,v 1,ar0,r1,steps e0,steps e1⟩
      ⟨yw,p 3,p 4,v 4,r3,a4r.symm,steps e3,steps e4,early⟩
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
    exact sep (diff 3 0 (by decide)) eq e3 e0 true
      ⟨(steps e3).1,p 1,p 2,v 2,r1,a23.symm,steps e1,steps e2⟩
      ⟨yz,p 4,parent b.river,v 5,a34,rr,.inl ⟨steps e4,steps er,early⟩⟩
  · have eq : p 4 = p 1 := h.1.symm
    have r2 : p 4 ≠ p 2 := eq ▸ a12
    have r0 : p 4 ≠ p 0 := eq ▸ a01.symm
    have yz : Before rows (p 4) (v 5) (v 1) := by
      rw [eq]
      have hstep : Before rows (old.arc 1) (old.vertex 1) (old.vertex 2) := old.arcStep 1
      rw [h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2] at hstep
      exact hstep
    exact sep (diff 4 1 (by decide)) eq e4 e1 true
      ⟨(steps e4).1,p 2,p 3,v 3,r2,a34.symm,steps e2,steps e3⟩
      ⟨yz,parent b.river,p 0,v 0,a4r,r0,.inr ⟨steps er,steps e0,early⟩⟩
  · exact lastCase h.1.symm
  · exact lastCase h.1.symm

end OnlineReachabilityPreservers.Willow
