import StretchBounds
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap.Short
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l j : List P}
  {R : P → V → Prop}
open scoped Classical

def link (R : P → V → Prop) : Edge P V := fun t x y => R t x ∧ R t y

def jump (R : P → V → Prop) : Edge P V := fun t x y => link R t x y ∧ x≠y

theorem revPath (g : Run (link R) l x y) : Run (link R) l.reverse y x := by
  induction g with
  | nil => exact .nil
  | step e _ ih =>
    rw [List.reverse_cons]
    exact concatRun ih (.step ⟨e.2,e.1⟩ .nil)

theorem normalize (g : Run (link R) l x y) :
    ∃ i, i ⊆ l ∧ i.Nodup ∧ Run (jump R) i x y := by
  induction g with
  | nil => exact ⟨[],List.Subset.refl _,by simp,.nil⟩
  | @step r l x z y e _ ih =>
    obtain ⟨i,u,nd,w⟩ := ih
    by_cases m : r ∈ i
    · obtain ⟨a,b,c,v,rfl,_,g,k⟩ := cutRun w m
      have st := List.Subset.trans (List.subset_append_right a (r::b))
        (List.Subset.trans u (List.subset_cons_of_subset r (List.Subset.refl _)))
      have nd' := (List.nodup_append.mp nd).2.1
      by_cases eq : x=v
      · subst v
        exact ⟨_,List.Subset.trans (List.subset_cons_of_subset r (List.Subset.refl _)) st,
          (List.nodup_cons.mp nd').2,k⟩
      exact ⟨_,st,nd',.step ⟨⟨e.1,g.1.2⟩,eq⟩ k⟩
    by_cases eq : x=z
    · subst z; exact ⟨_,List.subset_cons_of_subset r u,nd,w⟩
    exact ⟨_,List.cons_subset_cons _ u,List.nodup_cons.mpr ⟨m,nd⟩,.step ⟨e,eq⟩ w⟩

def PriorBan (R : P → V → Prop) (A : P → P → Prop) (d : Nat) :=
  ∀ ⦃t x y l⦄, link R t x y → Run (link R) l x y → (∀ i∈l, A i t) → l.length≤d → x=y

def Ban (R : P → V → Prop) (d : Nat) :=
  ∀ ⦃t x y l⦄, link R t x y → Run (link R) l x y → t∉l → l.length≤d → x=y

theorem plain (g : Run (jump R) l x y) : Run (link R) l x y := by
  induction g with
  | nil => exact .nil
  | step e _ ih => exact .step e.1 ih

theorem cycle (o : Strict A) (ban : PriorBan R A d) : Ban R d := by
  intro t x y l e g no len
  obtain ⟨i,subI,nd,run⟩ := normalize g
  have size := Nat.le_trans (nd.length_le_of_subset subI) len
  have ne : t∉i := fun h => no (subI h)
  obtain ⟨r,m,top⟩ := latest o (t::i) (by simp)
  rcases List.mem_cons.mp m with rfl|inside
  · exact ban e (plain run) (fun q j => (top q (.tail _ j)).resolve_left
      (fun eq => ne (eq ▸ j))) size
  obtain ⟨a,b,u,v,rfl,h,c,k⟩ := cutRun run inside
  have rne : r≠t := fun eq => ne (eq ▸ inside)
  have na : r∉a := fun j => (List.nodup_append.mp nd).2.2 _ j _ (.head _) rfl
  have nb := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have path := concatRun (plain k) (Run.step (show link R t y x from ⟨e.2,e.1⟩) (plain h))
  exfalso
  apply c.2
  symm
  apply ban ⟨c.1.2,c.1.1⟩ path
  · intro q j
    rcases List.mem_append.mp j with p|p
    · exact (top q (.tail _ (List.mem_append_right _ (.tail _ p)))).resolve_left
        (fun eq => nb (eq ▸ p))
    rcases List.mem_cons.mp p with rfl|p
    · exact (top q (.head _)).resolve_left (Ne.symm rne)
    exact (top q (.tail _ (List.mem_append_left _ p))).resolve_left (fun eq => na (eq ▸ p))
  simp only [List.length_append,List.length_cons] at size ⊢
  omega

end Bridge.Clean.Hop.Gap.Short
