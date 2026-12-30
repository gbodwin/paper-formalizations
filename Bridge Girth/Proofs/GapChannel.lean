import PackPower
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l : List P}

/-- Each label acts in exactly one of the two roles. Its permitted
jumps form a rectangle, so splicing repeated labels is valid. -/
def channel (s : Rows P V) (E : Edge P V) (q : P) (f : P → Nat) : Edge P V :=
  fun r x y =>
    (f r=0 ∧ joint s q r x ∧ ∀ w, joint s q r w → E r w y) ∨
    (f r=1 ∧ joint s q r y ∧ ∀ w, joint s q r w → E r x w)

theorem edge (e : channel s E q f t x y) : E t x y :=
  e.elim (fun a => a.2.2 x a.2.1) (fun a => a.2.2 y a.2.1)

theorem rect (a : channel s E q f t x y) (b : channel s E q f t u v) :
    channel s E q f t x v := by
  rcases a with ⟨e,m,h⟩|⟨e,m,h⟩ <;> rcases b with ⟨g,n,k⟩|⟨g,n,k⟩
  · exact .inl ⟨e,m,k⟩
  · omega
  · omega
  exact .inr ⟨e,n,h⟩

theorem compress (g : Run (channel s E q f) l x y) :
    ∃ i, i ⊆ l ∧ i.Nodup ∧ Run (channel s E q f) i x y := by
  induction g with
  | nil => exact ⟨[],List.Subset.refl _,by simp,.nil⟩
  | @step r l x z y e _ ih =>
    obtain ⟨i,u,nd,w⟩ := ih
    by_cases m : r ∈ i
    · obtain ⟨a,b,_,_,rfl,_,g,k⟩ := cutRun w m
      exact ⟨r::b,List.Subset.trans (List.subset_append_right _ _)
        (List.Subset.trans u (List.subset_cons_of_subset _ (List.Subset.refl _))),
        (List.nodup_append.mp nd).2.1,.step (rect e g) k⟩
    exact ⟨_,List.cons_subset_cons _ u,List.nodup_cons.mpr ⟨m,nd⟩,.step e w⟩

theorem noPrior (D : Data E s ps vs) (o : Strict A) (free : ∀ j, Free E A j)
    (e : E t x y) (prior : Seen (channel s E q f) (old A t) x y) : False := by
  obtain ⟨l,g,u⟩ := prior
  obtain ⟨i,sub',n,p⟩ := compress g
  have w : Run E i x y := by
    clear e g sub' n
    induction p with
    | nil => exact .nil
    | step a _ ih => exact .step (edge a) ih
  exact Scale.block (Time.law D o (free (i.length+2)) (by omega))
    e w n (fun r m => u r (sub' m)) (by omega)

theorem singleOld (D : Data E s ps vs) (o : Strict A) (free : ∀ j, Free E A j)
    (mx : inc s t x) (my : inc s t y)
    (g : Same (channel s E q f) (old A t) x y) : x=y := by
  apply Classical.byContradiction
  intro ne
  exact (D.sys.total mx my ne).elim (fun e => noPrior D o free e g.1)
    (fun e => noPrior D o free e g.2)

end Bridge.Clean.Hop.Gap
