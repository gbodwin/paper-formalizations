import Owner44
set_option autoImplicit false
namespace Hierarchy.Hop.Weighted
variable {V Q : Type} {G : Weighted V} {K l d N T : ℕ} {A : Cells G K}
  {P : A.Queries l Q} {q : Q} {x y u v : V} {H : Finset (V × V)}
  {n m a b i j : ℕ}

/-- All locations on walks with backward weight below T. -/
def Zone (G : Weighted V) (x y : V) (T : ℕ) (u : V) :=
  ∃ i j, G.Path x u i ∧ G.Path u y j ∧ i+j<T

def Inside (A : Cells G K) (x y : V) (T d : ℕ) :=
  ∀ u, G.Zone x y T u → A.tag d u = A.tag d x

/-- Reachability in the directed quotient of one parent cell. -/
inductive Forward (A : Cells G K) (d c : ℕ) : ℕ → ℕ → Prop
  | refl (a : ℕ) : Forward A d c a a
  | step {u v : V} : G.edge u v → A.tag (d+1) u = c → A.tag (d+1) v = c →
      Forward A d c (A.tag d u) (A.tag d v)
  | trans {a b c' : ℕ} : Forward A d c a b → Forward A d c b c' → Forward A d c a c'

/-- The actual selected route through one copy of the printed graph.
The uniqueness premise concerns only forward paths in the outer base
graph, not weighted or hop paths through the expanded copy. -/
structure Rail (P : A.Queries l Q) (q : Q) (d N T : ℕ) (x y : V) where
  entry : ℕ → V
  exit : ℕ → V
  phase : ℕ → ℕ
  first : entry 0 = x
  last : exit N = y
  same : ∀ i ≤ N, A.tag d (exit i) = A.tag d (entry i)
  index : ∀ i ≤ N, phase (A.tag d (entry i)) = i
  visited : ∀ i ≤ N, P.hit q d (A.tag d (entry i))
  cross : ∀ i < N, G.edge (exit i) (entry (i+1))
  localPath : ∀ i ≤ N, G.Path (entry i) (exit i) 0
  weight : ∀ u v, G.edge u v → A.tag (d+1) u = A.tag (d+1) x →
    A.tag (d+1) v = A.tag (d+1) x → A.tag d u ≠ A.tag d v →
    phase (A.tag d v) = phase (A.tag d u)+1 ∧ T ≤ G.level v-G.level u
  rigid : ∀ a, Forward A d (A.tag (d+1) x) (A.tag d x) a →
    Forward A d (A.tag (d+1) x) a (A.tag d y) →
    phase a ≤ N ∧ a = A.tag d (entry (phase a))

namespace Rail
variable (R : Rail P q d N T x y)
def atLevel (u : V) := R.phase (A.tag d u)
def Low (P : A.Queries l Q) (q : Q) (H : Finset (V × V)) :=
  ∀ u v, arc H u v → ¬P.Own q u v

theorem before (h : i ≤ N) : G.Path x (R.entry i) 0 := by
  induction i with
  | zero => rw [R.first];exact .nil _
  | succ i ih => exact .join (.join (ih (by omega)) (R.localPath i (by omega))) (.up (R.cross i h))

theorem after (h : i ≤ N) : G.Path (R.exit i) y 0 := by
  induction h using Nat.decreasingInduction with
  | self => rw [R.last]; exact .nil _
  | of_succ i hi ih => exact .join (.up (R.cross i hi)) (.join (R.localPath _ hi) ih)

variable (inside : Inside A x y T (d+1))
include inside in
theorem project (p : G.Path x u a) (w : G.Path u v n) (r : G.Path v y b)
    (h : a+n+b<T) :
    Forward A d (A.tag (d+1) x) (A.tag d u) (A.tag d v) ∧ R.atLevel u ≤ R.atLevel v := by
  induction w generalizing a b with
  | nil => exact ⟨.refl _,le_rfl⟩
  | @up u v e =>
    have i := inside u ⟨_,_,p,.join (.up e) r,by omega⟩
    have j := inside v ⟨_,_,.join p (.up e),r,by omega⟩
    refine ⟨.step e i j,?_⟩
    unfold atLevel
    by_cases f : A.tag d u = A.tag d v
    · rw [f]
    rw [(R.weight u v e i j f).1]
    omega
  | @down u v e =>
    have i := inside v ⟨_,_,p,.join (.down e) r,by omega⟩
    have j := inside u ⟨_,_,.join p (.down e),r,by omega⟩
    have f : A.tag d u = A.tag d v := by
      by_contra g
      have := (R.weight u v e j i g).2
      omega
    unfold atLevel
    rw [f]
    exact ⟨.refl _,le_rfl⟩
  | join l t ih jh =>
    obtain ⟨f,g⟩ := ih p (.join t r) (by omega)
    obtain ⟨s,u⟩ := jh (.join p l) r (by omega)
    exact ⟨.trans f s,g.trans u⟩

include inside in
theorem locate (h : G.Zone x y T u) :
    R.atLevel u ≤ N ∧ A.tag d u = A.tag d (R.entry (R.atLevel u)) ∧ P.hit q d (A.tag d u) := by
  obtain ⟨a,b,p,r,g⟩ := h
  have f := (R.project inside (.nil x) p r (by omega)).1
  have s := (R.project inside p r (.nil y) (by omega)).1
  obtain ⟨i,e⟩ := R.rigid _ f s
  exact ⟨i,e,e.symm ▸ R.visited _ i⟩

include inside in
theorem child (h : i ≤ N) (small : j ≤ T) : Inside A (R.entry i) (R.exit i) j d := by
  rintro z ⟨a,b,p,r,g⟩
  have u := R.before h
  have v := R.after h
  have f := (R.project inside u p (.join r v) (by omega)).2
  have t := (R.project inside (.join u p) r v (by omega)).2
  have c := (R.locate inside (u:=z) ⟨_,_,.join u p,.join r v,by omega⟩).2.1
  have e : R.atLevel z = i := by
    unfold atLevel at *
    rw [R.same i h,R.index i h] at t
    rw [R.index i h] at f
    omega
  rwa [e] at c

include inside in
theorem cut (safe : Low P q H) (p : G.Path x u a) (w : G.Hops H u v n m)
    (r : G.Path v y b) (h : a+n+b<T) (lo : R.atLevel u ≤ i) (hi : i < R.atLevel v) :
    ∃ c e f g, G.Hops H u (R.exit i) c f ∧ G.Hops H (R.entry (i+1)) v e g ∧
      n = c+e ∧ m = f+1+g := by
  induction w generalizing a b with
  | nil => omega
  | @up u v e =>
    have zu : G.Zone x y T u := ⟨_,_,p,.join (.up e) r,by omega⟩
    have zv : G.Zone x y T v := ⟨_,_,.join p (.up e),r,by omega⟩
    have ne : A.tag d u ≠ A.tag d v := by
      intro t
      unfold atLevel at lo hi
      rw [t] at lo; omega
    have t := (R.weight u v e (inside u zu) (inside v zv) ne).1
    change R.atLevel v = R.atLevel u+1 at t
    obtain ⟨_,c,_⟩ := R.locate inside zu
    obtain ⟨o,f,_⟩ := R.locate inside zv
    have gi : i<N := by omega
    rw [show R.atLevel u=i by omega,← R.same i gi.le] at c
    rw [show R.atLevel v=i+1 by omega] at f
    have it := R.cross i gi
    have q1 := A.bridge (Or.inl e) (Or.inl it) ne c f
    have q2 := A.bridge (Or.inr e) (Or.inr it) (Ne.symm ne) f c
    rw [q1,q2]
    exact ⟨0,0,0,0,.nil _,.nil _,rfl,rfl⟩
  | @down u v e =>
    have f := inside v ⟨_,_,p,.join (.down e) r,by omega⟩
    have g := inside u ⟨_,_,.join p (.down e),r,by omega⟩
    unfold atLevel at lo hi
    by_cases ne : A.tag d u = A.tag d v
    · rw [ne] at hi;omega
    have := (R.weight _ _ e g f ne).2
    omega
  | @hop u v n e s =>
    have zu : G.Zone x y T u := ⟨_,_,p,.join s.1 r,by omega⟩
    have zv : G.Zone x y T v := ⟨_,_,.join p s.1,r,by omega⟩
    have ne : A.tag d u ≠ A.tag d v := by
      intro t
      unfold atLevel at lo hi
      rw [t] at lo; omega
    exact (safe u v e ⟨d,(inside u zu).trans (inside v zv).symm,ne,
      (R.locate inside zu).2.2,(R.locate inside zv).2.2⟩).elim
  | @join u z v n t o l left right ih jh =>
    by_cases h1 : R.atLevel z ≤ i
    · obtain ⟨c,e,f,g,one,two,b1,b2⟩ := jh (.join p (G.expand left)) r (by omega) h1 hi
      exact ⟨_,_,_,_,.join left one,two,by omega,by omega⟩
    obtain ⟨c,e,f,g,one,two,b1,b2⟩ := ih p (.join (G.expand right) r) (by omega) lo (by omega)
    exact ⟨_,_,_,_,one,.join two right,by omega,by omega⟩
end Rail
end Hierarchy.Hop.Weighted
