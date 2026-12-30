import Extremal
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}

/-- Comparison of sums, invariant under a common preAdd and postAdd. -/
structure Costs (V : Type) where
  le : List (V × V) → List (V × V) → Prop
  refl : ∀ l, le l l
  trans : ∀ {l m u}, le l m → le m u → le l u
  total : ∀ l m, le l m ∨ le m l
  wrap : ∀ l m u v, le (u++l++v) (u++m++v) ↔ le l m

/-- Ordinary ordered additive costs, including arbitrary real edge lengths. -/
structure Scale (R : Type) where
  zero : R
  add : R → R → R
  le : R → R → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  total : ∀ a b, le a b ∨ le b a
  left : ∀ a, add zero a = a
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  preAdd : ∀ a b c, le (add a b) (add a c) ↔ le b c
  postAdd : ∀ a b c, le (add b a) (add c a) ↔ le b c

def cost (s : Scale R) (f : V × V → R) (l : List (V × V)) :=
  l.foldr (fun e t => s.add (f e) t) s.zero

theorem costJoin (s : Scale R) (f : V × V → R) (l m : List (V × V)) :
    cost s f (l++m)=s.add (cost s f l) (cost s f m) := by
  induction l with
  | nil => exact (s.left _).symm
  | cons a l ih => simp only [cost,List.cons_append,List.foldr_cons] at *;rw [ih,s.assoc]

def prices (s : Scale R) (f : V × V → R) : Costs V where
  le l m := s.le (cost s f l) (cost s f m)
  refl _ := s.refl _
  trans := s.trans
  total _ _ := s.total _ _
  wrap := by intro l m u v; simp only [costJoin,s.postAdd,s.preAdd]

inductive Path (G : List (V × V)) : V → V → List (V × V) → Prop
| nil (x : V) : Path G x x []
| step {x y z : V} {l : List (V × V)} : (x,y)∈G → Path G y z l → Path G x z ((x,y)::l)

theorem Path.join (h : Path G x y l) (g : Path G y z m) : Path G x z (l++m) := by
  induction h with
  | nil => exact g
  | step a _ ih => exact .step a (ih g)

theorem Path.split (h : Path G x y (l++m)) :
    ∃ z, Path G x z l ∧ Path G z y m := by
  induction l generalizing x with
  | nil => exact ⟨_,.nil _,h⟩
  | cons e l ih =>
    cases h with
    | step a b =>
      obtain ⟨z,i,j⟩ := ih b
      exact ⟨z,.step a i,j⟩

theorem Path.change (h : Path G x y l) (f : ∀ e∈l, e∈H) : Path H x y l := by
  induction h with
  | nil => exact .nil _
  | step _ _ ih => exact .step (f _ (by simp)) (ih (fun e m => f e (List.mem_cons_of_mem _ m)))

theorem Path.subset (h : Path G x y l) : l ⊆ G := by
  induction h with
  | nil => simp
  | step g _ ih => exact List.cons_subset.mpr ⟨g,ih⟩

theorem Path.dest (h : Path G x y l) (g : Path G x z l) : y=z := by
  induction h with
  | nil => cases g; rfl
  | step _ _ ih => cases g with | step _ w => exact ih w

theorem Path.fromEdge (h : Path G a b l) (g : (x,y)∈l) :
    ∃ u v, l=u++(x,y)::v ∧ Path G a x u ∧ Path G x b ((x,y)::v) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp g
  obtain ⟨z,m,n⟩ := h.split
  cases n with
  | step j k => exact ⟨_,_,rfl,m,.step j k⟩

end Bridge.Clean.Distance
