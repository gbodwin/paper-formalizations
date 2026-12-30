import CompressPrices
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}
open Cone
variable {X R : Type} {U : Units R}
variable {B : P × V → R} {C : P → V → V → R} {v₀ : P × V → Nat}


def pricedBy (E : Edge P V) (C : P → V → V → R) (x y : V) (d : R) :=
  ∃ q, NextEdge E q x y ∧ d=C q x y

def Realized (U : Units R) (E : Edge P V) (s : Rows P V)
    (B : P × V → R) (C : P → V → V → R) :=
  (∀ z ∈ s, U.lt U.zero (B z)) ∧
  (∀ ⦃q x y⦄, NextEdge E q x y → U.lt U.zero (C q x y) ∧
    U.add (B (q,x)) (C q x y) = B (q,y)) ∧
  ∀ ⦃r q x z y d m⦄, E r x y → NextEdge E q x z → q≠r →
    WalkCost (domain U) (pricedBy E C) z y d m →
    U.lt (B (r,y)) (U.add (B (r,x)) (U.add (C q x z) d))

theorem reorder (U : Units R) (a b c d : R) :
    U.add (U.add a b) (U.add c d) = U.add (U.add a c) (U.add b d) := by
  rw [U.assoc,← U.assoc b,U.commute b c,U.assoc c b,← U.assoc]

theorem monotoneScalar (D : Data E s ps vs) (ok : Realized U E s B C)
    (pres : Preserves U B v₀ s (n+1)) : increasing E v₀ := by
  intro q x y e
  obtain ⟨mx,my⟩ := D.sys.support e.1
  have h := U.translate _ _ (B (q,x)) (ok.2.1 e).1
  rw [U.left,U.commute (C q x y),(ok.2.1 e).2] at h
  have cmp := pres (a := [(q,x)]) (b := [(q,y)]) (by simp [show (q,x) ∈ s from mx])
    (by simp [show (q,y) ∈ s from my]) (by simp) (by simp) (by rw [one,one]; exact h)
  simpa using cmp

def foreignBy (E : Edge P V) (C : P → V → V → R) (r : P) (x y : V) (d : R) :=
  ∃ q, NextEdge E q x y ∧ q≠r ∧ d=C q x y

theorem widen {d : R} (walk : WalkCost (domain U) (foreignBy E C r) x y d m) :
    WalkCost (domain U) (pricedBy E C) x y d m := by
  induction walk with
  | stay => exact .stay _
  | go g _ ih =>
    obtain ⟨q,e,_,h⟩ := g
    exact .go ⟨q,e,h⟩ ih

theorem pricey {d : R} (D : Data E s ps vs) (ok : Realized U E s B C)
    (e : E r x y) (walk : WalkCost (domain U) (foreignBy E C r) x y d m) :
    U.lt (B (r,y)) (U.add (B (r,x)) d) := by
  cases walk with
  | stay => exact False.elim (D.sys.irr e)
  | go g t =>
    obtain ⟨q,h,ne,rfl⟩ := g
    exact ok.2.2 e h ne (widen t)

theorem tally (D : Data E s ps vs) (ok : Realized U E s B C)
    (up : increasing E v₀) (trip : Trip (outside E v₀ r) x y k m) :
    ∃ a b : List (P × V), ∃ d, a ⊆ s ∧ b ⊆ s ∧ a.length=m ∧ b.length=m ∧
      WalkCost (domain U) (foreignBy E C r) x y d m ∧
      U.add (value U B a) d = value U B b ∧ (a.map v₀).sum+k=(b.map v₀).sum := by
  induction trip with
  | stay =>
    exact ⟨[],[],U.zero,by simp,by simp,rfl,rfl,.stay _,U.left _,rfl⟩
  | @go x y z c d m edge t ih =>
    obtain ⟨a,b,w,sa,sb,la,lb,path,eq,add⟩ := ih
    obtain ⟨q,ne,e,rfl⟩ := edge
    obtain ⟨mx,my⟩ := D.sys.support e.1
    refine ⟨(q,x)::a,(q,y)::b,U.add (C q x y) w,List.cons_subset.mpr ⟨mx,sa⟩,
      List.cons_subset.mpr ⟨my,sb⟩,by simp [la],by simp [lb],.go ⟨q,e,ne,rfl⟩ path,?_,?_⟩
    · change U.add (U.add (B (q,x)) (value U B a)) _ = U.add (B (q,y)) (value U B b)
      rw [reorder,eq,(ok.2.1 e).2]
    have := up e
    simp only [List.map_cons,List.sum_cons,price]; omega

end Bridge.Clean.Hop.Core
