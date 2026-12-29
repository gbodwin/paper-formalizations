import Directed
import Undirected
import Asymptotic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Sqrt

noncomputable section
set_option autoImplicit false
namespace BBW.Pad

variable {V : Type} {m : ℕ} {E : V → V → Prop} {x y : V}
abbrev Plus (V : Type) (m : ℕ) := V ⊕ Fin m
def Arc (E : V → V → Prop) : Plus V m → Plus V m → Prop
  | .inl a, .inl b => E a b
  | _,_ => False

def up (g : Weight V) : Weight (Plus V m)
  | .inl a, .inl b => g a b
  | _,_ => 1
def down (w : Weight (Plus V m)) : Weight V := fun a b => w (.inl a) (.inl b)

theorem forward (p : Walk E x y) :
    ∃ q : Walk (Arc (m := m) E) (.inl x) (.inl y),
      q.nodes = p.nodes.map Sum.inl ∧ ∀ w, q.cost w = p.cost (down w) := by
  induction p with
  | nil => exact ⟨.nil _,rfl,fun _ => rfl⟩
  | @cons a b y e _ ih =>
    obtain ⟨q,hq,c⟩ := ih
    refine ⟨Walk.cons (show Arc (m := m) E (.inl a) (.inl b) from e) q,?_,?_⟩
    · simp only [Walk.nodes,List.map_cons,hq]
    · intro w; simp only [Walk.cost,c]; rfl

theorem backward {u v : Plus V m} (q : Walk (Arc E) u v)
    (hu : u = .inl x) (hv : v = .inl y) :
    ∃ p : Walk E x y, q.nodes = p.nodes.map Sum.inl ∧ ∀ w, q.cost w = p.cost (down w) := by
  induction q generalizing x with
  | nil =>
    have he := Sum.inl.inj (hu.symm.trans hv)
    subst y
    subst_vars
    exact ⟨.nil _,rfl,fun _ => rfl⟩
  | @cons a b c e r ih =>
    subst a
    cases b with
    | inr => exact False.elim e
    | inl z =>
      obtain ⟨p,hp,cost⟩ := ih (x := z) rfl hv
      refine ⟨.cons (y := z) e p,?_,?_⟩
      · simp only [Walk.nodes,List.map_cons,hp]
      · intro w; simp only [Walk.cost,cost]; rfl

theorem liftPath (p : Path E x y) :
    ∃ q : Path (Arc (m := m) E) (.inl x) (.inl y), ∀ w, q.val.cost w = p.val.cost (down w) := by
  obtain ⟨q,nodes,cost⟩ := forward (m := m) p.val
  exact ⟨⟨q,by rw [nodes]; exact p.property.map (fun _ _ e => Sum.inl.inj e)⟩,cost⟩

theorem restrictPath (q : Path (Arc (m := m) E) (.inl x) (.inl y)) :
    ∃ p : Path E x y, ∀ w, q.val.cost w = p.val.cost (down w) := by
  obtain ⟨p,nodes,cost⟩ := backward q.val rfl rfl
  have nd := q.property
  rw [nodes] at nd
  exact ⟨⟨p,List.Nodup.of_map _ nd⟩,cost⟩

theorem acyclic (dag : Acyclic E) : Acyclic (Arc (m := m) E) := by
  intro a b e p
  cases a <;> cases b <;> try exact False.elim e
  obtain ⟨q,_,_⟩ := backward p rfl rfl
  exact dag e q

theorem positive {g : Weight V} (pos : Positive E g) : Positive (Arc (m := m) E) (up g) := by
  intro a b e
  cases a <;> cases b <;> try exact False.elim e
  exact pos e

theorem restrict {w : Weight (Plus V m)} {g : Weight V} {β α : ℝ}
    (pres : TwoSided (Arc E) (up g) w β α) : TwoSided E g (down w) β α := by
  intro a b p hp t
  obtain ⟨q,c⟩ := liftPath (m := m) p
  obtain ⟨r,d⟩ := liftPath (m := m) t
  have hq : Approx β w q := by
    intro s
    obtain ⟨z,f⟩ := restrictPath s
    rw [c,f]
    exact hp z
  have bound := pres q hq r
  rw [c,d] at bound
  exact bound

theorem preserveAspect {w : Weight (Plus V m)} {r : ℝ} (pos : Positive (Arc E) w)
    (ar : Aspect E (down w) r) : Aspect (Arc E) w r := by
  obtain ⟨_,a,b,⟨⟨u,v,e,hu⟩,lo⟩,⟨⟨x,y,f,hx⟩,hi⟩,he⟩ := ar
  refine ⟨pos,a,b,⟨⟨.inl u,.inl v,e,hu⟩,?_⟩,⟨⟨.inl x,.inl y,f,hx⟩,?_⟩,he⟩
  · intro i j h
    cases i <;> cases j <;> try exact False.elim h
    exact lo h
  · intro i j h
    cases i <;> cases j <;> try exact False.elim h
    exact hi h

def Forces (E : V → V → Prop) (g : Weight V) (β α b : ℝ) :=
  Positive E g ∧ ∀ h, Positive E h → TwoSided E g h β α → ∃ r, Aspect E h r ∧ b ≤ r

theorem extend {g : Weight V} {β α b : ℝ} (force : Forces E g β α b) :
    Forces (Arc (m := m) E) (up g) β α b := by
  refine ⟨positive force.1,?_⟩
  intro h pos pres
  have hp : Positive E (down h) := fun x y e => pos (u := .inl x) (v := .inl y) e
  obtain ⟨r,ar,hr⟩ := force.2 _ hp (restrict pres)
  exact ⟨r,preserveAspect pos ar,hr⟩

end BBW.Pad
