import DPStatement
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {s : Scale R} {f : V × V → R} {o : V × V → V × V} {vs : List V}
variable {C : Costs V}

def Required (C : Costs V) (G : List (V × V)) (d e : V × V) :=
  (∃ l, Min C G d.1 d.2 l) ∧ ∀ l, Min C G d.1 d.2 l → e∈l

def Assigned (C : Costs V) (G D : List (V × V)) (o : V × V → V × V) :=
  ∀ e∈G, o e∈D ∧ Required C G (o e) e

theorem Min.front (b : Min C G x z (l++m)) (i : Path G x y l) (j : Path G y z m) :
    Min C G x y l := ⟨i,fun _ h => (C.wrap _ _ [] m).mp (b.2 _ (h.join j))⟩

theorem Min.back (b : Min C G x z (l++m)) (i : Path G x y l) (j : Path G y z m) :
    Min C G y z m := by
  refine ⟨j,fun u h => (C.wrap _ _ l []).mp ?_⟩
  simpa using b.2 _ (i.join h)

theorem Min.weaken (b : Min C G x y l) (a : Path G x y m) (c : C.le m l) :
    Min C G x y m := ⟨a,fun _ p => C.trans c (b.2 _ p)⟩

theorem Min.merge (b : Min C G x z (l++m)) (i : Path G x y l) (j : Path G y z m)
    (p : Min C G x y u) : Min C G x z (u++m) :=
  b.weaken (p.1.join j) (Costs.plus (p.2 _ i) (C.refl m))

theorem Path.freeCost (pos : Positive C G) (a : Path G x y l) : C.le [] l := by
  induction a with
  | nil => exact C.refl _
  | step e _ ih => exact Costs.plus ((C.total [] [_]).resolve_right (pos _ e)) ih

theorem Path.zeroOnly (pos : Positive C G) (a : Path G x y l) (b : C.le l []) : l=[] := by
  cases a with
  | nil => rfl
  | @step x y z l i j =>
    exact False.elim (pos _ i (C.trans (Costs.plus (C.refl [(x,y)]) (j.freeCost pos)) b))

theorem Min.noReturn (pos : Positive C G) (b : Min C G x y (l++m)) (i : Path G x x l)
    (j : Path G x y m) : l=[] := i.zeroOnly pos ((b.front i j).2 _ (.nil _))

theorem Min.firstArc (pos : Positive C G) (b : Min C G x z l) (a : (x,y)∈l) :
    ∃ u, l=(x,y)::u := by
  obtain ⟨r,t,rfl,i,j⟩ := b.1.fromEdge a
  rw [b.noReturn pos i j]; exact ⟨_,rfl⟩

theorem Min.noLater (pos : Positive C G) (b : Min C G x z ((x,y)::l)) :
    ∀ q∈l, q.1≠x := by
  rintro ⟨a,t⟩ i h
  change a=x at h
  subst a
  cases b.1 with
  | step u v =>
    obtain ⟨r,w,rfl,g,j⟩ := v.fromEdge i
    have eq := b.noReturn (l:=(x,y)::r) pos (.step u g) j
    contradiction

end Bridge.Clean.Distance
