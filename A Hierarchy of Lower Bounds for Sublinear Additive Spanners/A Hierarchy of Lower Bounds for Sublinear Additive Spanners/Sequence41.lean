import PortPad
set_option autoImplicit false
open Hierarchy.Hop Hierarchy.Hop.Weighted
namespace Ports
variable {V Q : Type} {G : Weighted V} {K l d N T i n m : ℕ} {A : G.Cells K}
  {P : A.Queries l Q} {q : Q} {x y u v : V} {a b : List (V × V)}

/-- Ordered list of traversed edges. The index counts backwards weight. -/
inductive Trace (G : Weighted V) : V → V → ℕ → List (V × V) → Prop
  | nil (u : V) : Trace G u u 0 []
  | up {x y z n s} : G.edge x y → Trace G y z n s → Trace G x z n ((x,y)::s)
  | down {x y z n s} : G.edge y x → Trace G y z n s →
      Trace G x z (G.level x-G.level y+n) ((x,y)::s)

theorem Trace.append (p : Trace G x y n a) (t : Trace G y u m b) :
    Trace G x u (n+m) (a++b) := by
  induction p with
  | nil => simpa using t
  | up e _ ih => exact .up e (ih t)
  | down e _ ih => rw [Nat.add_assoc];exact .down e (ih t)

theorem Trace.path (p : Trace G x y n a) : G.Path x y n := by
  induction p with
  | nil => exact .nil _
  | up e _ ih => simpa only [Nat.zero_add] using Trek.join (.up e) ih
  | down e _ ih => exact .join (.down e) ih

theorem spell (p : G.Path x y n) : ∃ s, Trace G x y n s := by
  induction p with
  | nil => exact ⟨_,.nil _⟩
  | up e => exact ⟨_,.up e (.nil _)⟩
  | down e => exact ⟨_,.down e (.nil _)⟩
  | join _ _ i j => exact ⟨_,i.choose_spec.append j.choose_spec⟩

theorem stationary (p : Trace G x x 0 a) : a=[] := by
  generalize z : 0=n at p
  cases p with
  | nil => rfl
  | up e t =>
    have := G.up _ _ e
    have h := G.nonnegative t.path
    unfold Weighted.cost at h;omega
  | down e => have := G.up _ _ e;omega

def Fixed (G : Weighted V) (x y : V) :=
  ∀ {a b}, Trace G x y 0 a → Trace G x y 0 b → a=b

theorem same (h : x=y) : Fixed G x y := by
  subst y
  exact fun p r => (stationary p).trans (stationary r).symm

variable (R : Rail P q d N T x y) (inside : Inside A x y T (d+1)) (ht : 0<T)

include inside ht in
theorem split (p : G.Path x u 0) (w : Trace G u v 0 a) (r : G.Path v y 0)
    (lo : R.atLevel u ≤ i) (hi : i < R.atLevel v) :
    ∃ s t, Trace G u (R.exit i) 0 s ∧ Trace G (R.entry (i+1)) v 0 t ∧
      a = s ++ (R.exit i,R.entry (i+1))::t := by
  generalize h : 0=n at w
  induction w with
  | nil => omega
  | down e => have := G.up _ _ e;omega
  | @up u z v n s e w ih =>
    subst n
    by_cases k : R.atLevel z ≤ i
    · obtain ⟨a,b,f,g,t⟩ := ih (.join p (.up e)) r k hi rfl
      exact ⟨_,b,.up e f,g,by rw [t];rfl⟩
    have zu : G.Zone x y T u := ⟨_,_,p,.join (.up e) (.join w.path r),ht⟩
    have zv : G.Zone x y T z := ⟨_,_,.join p (.up e),.join w.path r,ht⟩
    have ne : A.tag d u ≠ A.tag d z := by
      intro t;unfold Rail.atLevel at lo k;rw [t] at lo;omega
    have t := (R.weight u z e (inside u zu) (inside z zv) ne).1
    change R.atLevel z = R.atLevel u+1 at t
    obtain ⟨_,c,_⟩ := R.locate inside zu
    obtain ⟨o,f,_⟩ := R.locate inside zv
    have gi : i<N := by omega
    rw [show R.atLevel u=i by omega,← R.same i gi.le] at c
    rw [show R.atLevel z=i+1 by omega] at f
    have it := R.cross i gi
    have u1 := A.bridge (Or.inl e) (Or.inl it) ne c f
    have u2 := A.bridge (Or.inr e) (Or.inr it) (Ne.symm ne) f c
    subst u z
    exact ⟨[],s,.nil _,w,rfl⟩
end Ports
