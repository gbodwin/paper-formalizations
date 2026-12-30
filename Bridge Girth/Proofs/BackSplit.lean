import BackPath
set_option autoImplicit false
namespace Bridge.Clean.Hop.Reverse
open Dye Core Time.Nest.Scale
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T w : Nat}
  {R : V → V → Prop} {f : P → V → Nat} {r q : P} {x y z : V} {l : List P}


def branch (f : P → V → Nat) (z : P × V) := (z.1,f z.1 z.2)

def child (E : Edge P V) (f : P → V → Nat) : Edge (P × Nat) V :=
  fun q x y => E q.1 x y ∧ f q.1 x=q.2 ∧ f q.1 y=q.2

def Follows (E : Edge P V) (R : V → V → Prop) (f : P → V → Nat) :=
  ∀ ⦃r x y⦄, E r x y → f r x=f r y → R x y

theorem project (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (tr : Closed R) (ok : Forward E R) (fit : Follows E R f)
    (c : P × Nat) (m : inc s c.1 x) (i : f c.1 x=c.2)
    (a : Prior (child E f) (ordered A) c x y) :
    ∃ l, Run (alongR E R) l x y ∧ ∀ q ∈ l, A q c.1 := by
  induction a with
  | same => exact ⟨[],.nil,by simp⟩
  | @step q y z _ pr e ih =>
    obtain ⟨l,b,h⟩ := ih
    rcases pr with p|⟨eq,lt⟩
    · have u := fit e.1 (e.2.1.trans e.2.2.symm)
      refine ⟨_,concatRun b (.step ⟨e.1,u⟩ .nil),?_⟩
      intro a ma
      rcases List.mem_append.mp ma with ma|ma
      · exact h a ma
      rw [List.mem_singleton.mp ma]; exact p
    exfalso
    have hit := (D.sys.support e.1).1
    have col := e.2.1
    rw [eq] at hit col
    cases b with
    | nil => exact Nat.ne_of_lt lt (col.symm.trans i)
    | step g t =>
      have path := ending tr g.2 t
      have ne : x≠y := by
        intro same; subst y; exact Nat.ne_of_lt lt (col.symm.trans i)
      have edge := (D.sys.total m hit ne).resolve_right (fun u => ok u path)
      exact deny D o free tr ok edge (.step g t) h

theorem separated (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (tr : Closed R) (ok : Forward E R) (fit : Follows E R f) :
    Separated (child E f) (ordered A) := by
  intro c x y e a
  obtain ⟨_,b,h⟩ := project D o free tr ok fit c (D.sys.support e.1).1 e.2.1 a
  exact deny D o free tr ok e.1 b h

end Bridge.Clean.Hop.Reverse
