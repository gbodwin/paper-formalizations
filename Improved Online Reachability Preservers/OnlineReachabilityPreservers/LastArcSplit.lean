import OnlineReachabilityPreservers.LastArcOrder
import OnlineReachabilityPreservers.LocalSourceCounting

/-! Only the first and fourth arcs can repeat a parent. The other two
sides of the resulting triangle are actual steps inside single blocks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {src rows : Fin p → List (Fin n)} {i j c a : Fin p} {x y z t : Fin n}

/-- The original second arc comes later than both other rows. -/
def Rising (rows : Fin p → List (Fin n)) (i j a : Fin p) (x y z : Fin n) :=
  Triangle rows i j a x y z ∧ i < j ∧ a < j

def Step (src rows : Fin p → List (Fin n)) (W : ℕ) (i : Fin p) (x y : Fin n) :=
  Before rows i x y ∧ block src W i x = block src W i y

set_option maxHeartbeats 600000 in
theorem split {J : Type*} [LinearOrder J]
    {pieces : J → List (Fin n)} (parent : J → Fin p)
    (base : Support src rows 6) (sub : ∀ b, (rows b).Sublist (src b))
    (ready : Ready src rows W 2) (free : HalfBridgeFree (Before rows) 6)
    (mono : Monotone parent)
    (project : ∀ {i x y}, Before pieces i x y → Step src rows W (parent i) x y)
    (apart : ∀ {i j x y}, i ≠ j → parent i = parent j → x ∈ pieces i → y ∈ pieces j →
      block src W (parent i) x ≠ block src W (parent i) y)
    (avoid : ∀ ⦃i j c x y z⦄, Rising rows i j c x y z →
      block src W i x < block src W i y →
      Step src rows W j y z → Step src rows W c x z → False) :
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
  have early : p 4 < parent b.river := (mono earlier.le).lt_of_ne a4r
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
    have lt : block src W (p 3) (v 4) < block src W (p 3) (v 0) :=
      (Nat.div_le_div_right (c := W) (base.lift yz).2.2.le).lt_of_ne
        (apart (diff 3 0 (by decide)) eq e3.2.1 e0.1)
    exact avoid ⟨tri,last_later base ready tri (project er).2,early⟩ lt (project er) (project e4)
  · have eq : p 4 = p 1 := h.1.symm
    have r0 : p 4 ≠ p 0 := eq ▸ a01.symm
    have yz : Before rows (p 4) (v 5) (v 1) := by
      rw [eq]
      have hstep : Before rows (old.arc 1) (old.vertex 1) (old.vertex 2) := old.arcStep 1
      rw [h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2] at hstep
      exact hstep
    have tri : Triangle rows (parent b.river) (p 4) (p 0) (v 0) (v 5) (v 1) :=
      ⟨a4r.symm,ar0.symm,r0.symm,steps er,yz,steps e0⟩
    exact first_crosses base sub ready tri (project er).2
  · have xz : Before rows (parent b.river) (v 0) (v 2) := by
      rw [← h.1]
      have f : Before rows old.river (old.vertex 0) (old.vertex 2) := old.riverStep
      rw [h.2.1,h.2.2.2.2.1,h.2.2.2.2.2] at f
      exact f
    have rp : parent b.river ≠ p 1 := by rw [← h.1];exact a12.symm
    have tri : Triangle rows (p 0) (p 1) (parent b.river) (v 0) (v 1) (v 2) :=
      ⟨a01,ar0,rp,steps e0,steps e1,xz⟩
    exact first_crosses base sub ready tri (project e0).2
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

end OnlineReachabilityPreservers.LastArc
