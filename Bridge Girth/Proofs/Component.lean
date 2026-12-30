import WitnessPrice
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}
open Cone
variable {X R : Type} {U : Units R}
variable {B : P × V → R} {C : P → V → V → R} {v₀ : P × V → Nat}
variable {M N : P → Prop} {rank : V → Nat}


def Seen (E : Edge P V) (M : P → Prop) (x y : V) :=
  ∃ l, Run E l x y ∧ ∀ r ∈ l, M r

def Same (E : Edge P V) (M : P → Prop) (x y : V) :=
  Seen E M x y ∧ Seen E M y x

def old (A : P → P → Prop) (r q : P) := A q r
def now (A : P → P → Prop) (r q : P) := q=r ∨ A q r

theorem reflSame (E : Edge P V) (M : P → Prop) (x : V) : Same E M x x :=
  ⟨⟨[],.nil,by simp⟩,⟨[],.nil,by simp⟩⟩

theorem Seen.trans (a : Seen E M x y) (b : Seen E M y z) : Seen E M x z := by
  obtain ⟨l,h,c⟩ := a
  obtain ⟨i,g,d⟩ := b
  exact ⟨_,concatRun h g,fun r m => (List.mem_append.mp m).elim (c r) (d r)⟩

theorem Same.trans (a : Same E M x y) (b : Same E M y z) : Same E M x z :=
  ⟨a.1.trans b.1,b.2.trans a.2⟩

theorem Same.lift (a : Same E M x y) (le : ∀ r, M r → N r) : Same E N x y := by
  have up : ∀ ⦃u v⦄, Seen E M u v → Seen E N u v := by
    rintro u v ⟨l,h,c⟩
    exact ⟨l,h,fun q m => le q (c q m)⟩
  exact ⟨up a.1,up a.2⟩

theorem priorRun (t : Run E l x y) (early : ∀ q ∈ l, A q r)
    (a : Prior E A r z x) : Prior E A r z y := by
  induction t with
  | nil => exact a
  | step e _ ih =>
    exact ih (fun _ m => early _ (List.mem_cons_of_mem _ m))
      (.step a (early _ List.mem_cons_self) e)

theorem oneOld (D : Data E s ps vs) (sep : Separated E A)
    (a : inc s r x) (b : inc s r y) (h : Same E (old A r) x y) : x=y := by
  apply Classical.byContradiction
  intro ne
  rcases D.sys.total a b ne with e|e
  · obtain ⟨_,t,prior⟩ := h.1
    exact sep e (priorRun t prior .same)
  obtain ⟨_,t,prior⟩ := h.2
  exact sep e (priorRun t prior .same)

def First (E : Edge P V) (M : P → Prop) (vs : List V) (rank : V → Nat) (x y : V) :=
  y ∈ vs ∧ Same E M x y ∧ ∀ z ∈ vs, Same E M x z → rank y ≤ rank z

def stays (E : Edge P V) (A : P → P → Prop) (vs : List V) (rank : V → Nat) (q : P) (x : V) :=
  ∃ y, First E (old A q) vs rank x y ∧ First E (now A q) vs rank x y

theorem firstOld (E : Edge P V) (M : P → Prop) (rank : V → Nat) (a : x ∈ vs) :
    ∃ y, First E M vs rank x y := by
  have m : x ∈ select vs (Same E M x) := sel.mpr ⟨a,reflSame _ _ _⟩
  obtain ⟨y,p,_,_,h⟩ := ends _ rank (List.ne_nil_of_mem m)
  exact ⟨y,(sel.mp p).1,(sel.mp p).2,fun z q b => (h z (sel.mpr ⟨q,b⟩)).1⟩

end Bridge.Clean.Hop.Core
