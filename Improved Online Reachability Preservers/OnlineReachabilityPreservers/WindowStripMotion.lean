import OnlineReachabilityPreservers.WindowStripLinear

/-! Short walks change only the label coordinates they visit. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
variable {n d : ℕ}

def Motion (j : Fin n) (k : ℕ) (x y : Tag n d) :=
  ∃ w : Word n d, w.length ≤ k ∧ (∀ a ∈ w, a.1 ≠ j) ∧ read 64 w * x = y

namespace Motion
variable {j : Fin n} {k l : ℕ} {x y z : Tag n d}

theorem identity (j : Fin n) (x : Tag n d) : Motion j 0 x x :=
  ⟨[],le_rfl,by simp,one_mul _⟩

theorem trans (a : Motion j k x y) (b : Motion j l y z) : Motion j (k+l) x z := by
  obtain ⟨u,hu,offu,f⟩ := a
  obtain ⟨v,hv,offv,g⟩ := b
  refine ⟨v++u,by rw [List.length_append];omega,?_,?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (offv a) (offu a)
  have h : read 64 (v++u) = read 64 v * read 64 u := by simp [read]
  rw [h,mul_assoc,f,g]

theorem weaken (a : Motion j k x y) (h : k ≤ l) : Motion j l x y := by
  obtain ⟨w,e,p,q⟩ := a
  exact ⟨w,e.trans h,p,q⟩

variable [Nontrivial (ZMod d)] {b : Band n}

theorem to_base (lo : b.lo ≠ j) (hi : b.hi ≠ j) (x : Tag n d) :
    Motion j 2 x (b.project x).val := by
  refine ⟨[(b.lo,-axis b.lo (clear b.hi x)),(b.hi,-axis b.hi x)],le_rfl,?_,?_⟩
  · simp [lo,hi]
  simp [Band.project,clear,mul_assoc]

theorem from_base (lo : b.lo ≠ j) (hi : b.hi ≠ j) (x : Tag n d) :
    Motion j 2 (b.project x).val x := by
  refine ⟨[(b.hi,axis b.hi x),(b.lo,axis b.lo (clear b.hi x))],le_rfl,?_,?_⟩
  · simp [lo,hi]
  simp [Band.project,mul_assoc]

end Motion
namespace Layout
variable {N : ℕ} [NeZero d] [Nontrivial (ZMod d)]
def Away (j : Fin (Dim N)) (k : Place N) :=
  2*j.val+6 < 3*k.val ∨ 3*k.val+6 < 2*j.val

theorem Away.node_off {j : Fin (Dim N)} {k : Place N} (h : Away j k) :
    (node k).lo ≠ j ∧ (node k).hi ≠ j := by
  unfold Away at h
  simp only [ne_eq,Fin.ext_iff,node]
  omega

theorem Away.arm_off {j : Fin (Dim N)} {e : Edge N} {s : Bool}
    (h : Away j (side e s)) : (arm e).lo ≠ j ∧ (arm e).hi ≠ j := by
  simp only [ne_eq,Fin.ext_iff,arm]
  cases s <;> simp [Away,side] at h <;> omega

theorem motion {j : Fin (Dim N)} {i : Row N d} {x y : Vtx N d}
    (step : Step i x y) (l : Away j x.1) (r : Away j y.1) :
    Motion j 8 (rep x) (rep y) := by
  have a := l.node_off
  have b := r.node_off
  cases step with
  | main g u v _ =>
    exact ((Motion.from_base a.1 a.2 g).trans (Motion.to_base b.1 b.2 g)).weaken (by decide)
  | aux e s t g h eg eh _ =>
    have q := Away.arm_off (e := e.1) (s := s) l
    have eq := line_same.mp (eg.trans eh.symm)
    have u := Motion.to_base q.1 q.2 g
    rw [eq] at u
    exact ((Motion.from_base a.1 a.2 g).trans u).trans
      ((Motion.from_base q.1 q.2 h).trans (Motion.to_base b.1 b.2 h))

end Layout
end OnlineReachabilityPreservers.WindowStrip
