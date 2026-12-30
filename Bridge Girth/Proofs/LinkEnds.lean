import LinkOrders
set_option autoImplicit false
namespace Bridge.Clean.Distance.Link
open scoped Classical
open Hop
variable {P V R : Type} {s : Scale R} {G : Graph V} {vs : List V} {x y z : V}
  {b : R} {i j m k n p h c d T : Nat} {U : List (V × V)} {J : Arcs}
variable {N : Naming vs}
variable {E : Edge P V} {A : P → P → Prop} {B : Rows P V} {ps : List P} {r : P}

def Span (B : Rows P V) (E : Edge P V) (r : P) (e : V × V) :=
  E r e.1 e.2 ∧ ∀ x, inc B r x → ix E B r e.1 ≤ ix E B r x ∧ ix E B r x ≤ ix E B r e.2

noncomputable def goals (B : Rows P V) (E : Edge P V) (vs : List V) :=
  select (square vs) (fun e => ∃ r, Span B E r e)

theorem same (a : Data E B ps vs) (p : inc B r x) (q : inc B r y)
    (h : ix E B r x = ix E B r y) : x=y :=
  (a.compareIx p q (Nat.le_of_eq h)).resolve_right (fun b => Nat.ne_of_lt (a.rise b) h)

theorem goalsLe (a : Data E B ps vs) : (goals B E vs).length≤ps.length := by
  apply Time.Nest.Scale.Iter.byChoice (fun e r => Span B E r e)
    (sub.nodup (gridND a.vertices a.vertices))
  · intro e i
    obtain ⟨r,h⟩ := (sel.mp i).2
    exact ⟨_,a.row _ (a.sys.support h.1).1,h⟩
  intro e w q b c
  obtain ⟨m,n⟩ := a.sys.support b.1
  obtain ⟨i,j⟩ := a.sys.support c.1
  exact Prod.ext (same a m i (Nat.le_antisymm (b.2 _ i).1 (c.2 _ m).1))
    (same a n j (Nat.le_antisymm (c.2 _ n).2 (b.2 _ j).2))

theorem getSpan (a : Data E B ps vs) (e : E r x y) :
    ∃ d∈goals B E vs, Span B E r d := by
  obtain ⟨i,j⟩ := a.sys.support e
  let M := select B (fun z => z.1=r)
  have hit : ∀ u, inc B r u → (r,u)∈M := fun _ h => sel.mpr ⟨h,rfl⟩
  have g : M≠[] := by have b := hit x i; intro n;rw [n] at b;contradiction
  obtain ⟨⟨q,v⟩,l,⟨t,w⟩,m,h⟩ := ends M (fun z => ix E B r z.2) g
  obtain ⟨b,c⟩ := sel.mp l
  obtain ⟨d,f⟩ := sel.mp m
  change q=r at c;change t=r at f
  subst q t
  have u : ∀ z, inc B r z → ix E B r v ≤ ix E B r z ∧ ix E B r z ≤ ix E B r w :=
    fun z k => h _ (hit z k)
  have lt := a.rise e
  have h1 := (u _ i).1
  have h2 := (u _ j).2
  have s' : Span B E r (v,w) := by
    refine ⟨(a.compareIx b d (by omega)).resolve_left ?_,u⟩
    intro eq;subst w;omega
  exact ⟨_,sel.mpr ⟨squareMem.mpr ⟨a.col _ b,a.col _ d⟩,r,s'⟩,s'⟩

end Bridge.Clean.Distance.Link
