import BackPack
set_option autoImplicit false
namespace Bridge.Clean.Hop.Reverse
open Dye Core Time.Nest.Scale
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T w : Nat}
  {R : V → V → Prop} {f : P → V → Nat} {r q : P} {x y z : V} {l : List P}


def NoReturn (E : Edge P V) (f : P → V → Nat) :=
  ∀ ⦃r x y⦄, E r x y → ¬ Seen (child E f) (fun _ => True) y x

theorem test (D : Data E s ps vs) :
    NoReturn E f ↔ ∃ R, Closed R ∧ Forward E R ∧ Follows E R f := by
  constructor
  · intro no
    refine ⟨Seen (child E f) (fun _ => True),fun _ _ _ a b => a.trans b,no,?_⟩
    intro r x y e c
    exact ⟨[(r,f r y)],.step ⟨e,c,rfl⟩ .nil,by simp⟩
  rintro ⟨R,tr,ok,fit⟩ r x y e ⟨l,h,_⟩
  have up : ∀ {l y x}, Run (child E f) l y x → y=x ∨ R y x := by
    intro l y x a
    induction a with
    | nil => exact .inl rfl
    | step g _ ih =>
      have a := fit g.1 (g.2.1.trans g.2.2.symm)
      exact .inr (ih.elim (fun h => h ▸ a) (tr a))
  exact (up h).elim (fun z => D.sys.irr (z ▸ e : E r x x)) (ok e)

theorem intrinsic (D : Data E s ps vs) (o : Strict A) (g : Free E A ps.length)
    (no : NoReturn E f) : Separated (child E f) (ordered A) := by
  obtain ⟨_,tr,ok,fit⟩ := (test D).mp no
  exact separated D o (uncap D g) tr ok fit

theorem cheap {a : List (P × Nat)} (D : Data E s ps vs) (o : Strict A)
    (g : Free E A ps.length) (no : NoReturn E f) (uses : Uses s f a)
    (eh : EH vs.length p H) : s.length ≤ (H+1)*(p+a.length) := by
  obtain ⟨qs,b,dt⟩ := copyData D uses
  have h := weighted dt o.lift (intrinsic D o g no) eh
  rw [List.length_map] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (by omega))

end Bridge.Clean.Hop.Reverse
