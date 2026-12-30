import DPWalk
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

theorem leastSize (f : Nat → Prop) (k : Nat) (h : f k) :
    ∃ i, f i ∧ ∀ j, f j → i ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases g : ∃ l, l<k ∧ f l
    · obtain ⟨l,lt,m⟩ := g; exact ih l lt m
    exact ⟨k,h,fun j p => Nat.le_of_not_gt (fun lt => g ⟨j,lt,p⟩)⟩

def Min (C : Costs V) (G : List (V × V)) (x y : V) (l : List (V × V)) :=
  Path G x y l ∧ ∀ m, Path G x y m → C.le l m

def Best (C : Costs V) (G : List (V × V)) (x y : V) (l : List (V × V)) :=
  Min C G x y l ∧ ∀ m, Path G x y m → C.le m l → l.length≤m.length

theorem chooseBest (h : Min C G x y l) : ∃ m, Best C G x y m := by
  obtain ⟨_,⟨m,a,rfl⟩,b⟩ := leastSize
    (fun k => ∃ u, Min C G x y u ∧ u.length=k) l.length ⟨l,h,rfl⟩
  refine ⟨m,a,fun v hv lt => b _ ⟨v,⟨hv,?_⟩,rfl⟩⟩
  exact fun w hw => C.trans lt (a.2 w hw)

theorem Best.sameLen (h : Best C G x y l) (g : Best C G x y m) : l.length=m.length :=
  Nat.le_antisymm (h.2 _ g.1.1 (g.1.2 _ h.1.1)) (g.2 _ h.1.1 (h.1.2 _ g.1.1))

theorem Best.middle (h : Best C G a b (u++l++v)) (i : Path G a x u)
    (j : Path G x y l) (k : Path G y b v) : Best C G x y l := by
  refine ⟨⟨j,fun m p => (C.wrap _ _ _ _).mp (h.1.2 _ ((i.join p).join k))⟩,?_⟩
  intro m p le
  have := h.2 _ ((i.join p).join k) ((C.wrap _ _ _ _).mpr le)
  simp only [List.length_append] at this
  omega

theorem Best.first (h : Best C G x z (l++m)) (i : Path G x y l) (j : Path G y z m) :
    Best C G x y l := Best.middle (u:=[]) h (.nil x) i j

theorem Best.swap (h : Best C G a b (u++l++v)) (i : Path G a x u)
    (j : Path G x y l) (k : Path G y b v) (p : Best C G x y m) :
    Best C G a b (u++m++v) := by
  have le := (C.wrap _ _ u v).mpr (p.1.2 _ j)
  refine ⟨⟨(i.join p.1.1).join k,fun _ a => C.trans le (h.1.2 _ a)⟩,?_⟩
  intro w hw cmp
  have d := h.2 _ hw (C.trans cmp le)
  have e := p.sameLen (h.middle i j k)
  simp only [List.length_append] at *
  omega

noncomputable def depth (C : Costs V) (G : List (V × V)) (x y : V) :=
  if a : ∃ l, Best C G x y l then a.choose.length else 0

theorem Best.depthEq (h : Best C G x y l) : depth C G x y=l.length := by
  have i : ∃ m, Best C G x y m := ⟨l,h⟩
  unfold depth
  rw [dite_eq_left i]
  exact Best.sameLen i.choose_spec h

theorem samePlace (h : l++u=m++v) (e : l.length=m.length) : l=m ∧ u=v := by
  rcases List.append_eq_append_iff.mp h with ⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩ <;>
    simp only [List.length_append] at e <;>
    have z : s=[] := List.eq_nil_iff_forall_not_mem.mpr
      (fun _ i => by have := List.length_pos_of_mem i; omega) <;> simp [z]

end Bridge.Clean.Distance
