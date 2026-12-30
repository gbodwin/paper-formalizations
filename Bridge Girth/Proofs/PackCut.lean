import SampleStep
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

open scoped Classical
variable {u v : Rows P V} {S : V → Prop}

def Ranked (E : Edge P V) (s : Rows P V) :=
  ∃ (f : V → Nat) (b : Nat), (∀ x, f x < b) ∧
    ∀ ⦃r x y⦄, inc s r x → inc s r y → E r x y → f x < f y

theorem Ranked.trim (a : Ranked E s) (b : t.Sublist s) : Ranked E t := by
  obtain ⟨f,i,h,k⟩ := a
  exact ⟨f,i,h,fun _ _ _ x y => k (b.subset x) (b.subset y)⟩

def Across (E : Edge P V) (u v : Rows P V) :=
  ∀ ⦃r x y⦄, inc u r x → inc v r y → ¬ E r x y

theorem fuse (nd : s.Nodup) (us : u.Sublist s) (vs' : v.Sublist s)
    (a : Ranked E u) (b : Ranked E v) (cover : ∀ z ∈ u, S z.2)
    (off : ∀ z ∈ v, ¬ S z.2) (cross : Across E u v) :
    ∃ t : Rows P V, t.Sublist s ∧ Ranked E t ∧ u.length+v.length ≤ t.length := by
  obtain ⟨f,i,fi,h⟩ := a
  obtain ⟨g,j,gj,k⟩ := b
  let t := select s (fun z => z ∈ u ∨ z ∈ v)
  let l := fun x => if S x then j+f x else g x
  refine ⟨t,sub,⟨l,j+i+1,?_,?_⟩,?_⟩
  · intro x; have := fi x; have := gj x; unfold l; split <;> omega
  · intro r x y m n e
    rcases (sel.mp m).2 with xh|xh <;> rcases (sel.mp n).2 with yh|yh
    · simpa only [l,ite_eq_left (show S x from cover _ xh),ite_eq_left (show S y from cover _ yh),
        Nat.add_lt_add_iff_left] using Nat.add_lt_add_left (h xh yh e) j
    · exact False.elim (cross xh yh e)
    · rw [show l x=g x from ite_eq_right (off _ xh),show l y=j+f y from ite_eq_left (cover _ yh)]
      exact Nat.lt_of_lt_of_le (gj x) (Nat.le_add_right _ _)
    rw [show l x=g x from ite_eq_right (off _ xh),show l y=g y from ite_eq_right (off _ yh)]
    exact k xh yh e
  have z : (u++v).Nodup := List.nodup_append.mpr ⟨us.nodup nd,vs'.nodup nd,
    fun x mx y my eq => off y my (eq ▸ cover x mx)⟩
  rw [← List.length_append]
  apply z.length_le_of_subset
  intro x mx
  rcases List.mem_append.mp mx with m|m
  · exact sel.mpr ⟨us.subset m,.inl m⟩
  exact sel.mpr ⟨vs'.subset m,.inr m⟩

theorem combine (nd : s.Nodup) (us : u.Sublist s) (vs' : v.Sublist s)
    (a : Ranked E u) (b : Ranked E v) (cover : ∀ z ∈ u, S z.2)
    (off : ∀ z ∈ v, ¬ S z.2) (cross : Across E u v ∨ Across E v u) :
    ∃ t : Rows P V, t.Sublist s ∧ Ranked E t ∧ u.length+v.length ≤ t.length := by
  rcases cross with m|m
  · exact fuse nd us vs' a b cover off m
  rw [Nat.add_comm]
  exact fuse (S:=fun x => ¬ S x) nd vs' us b a off (fun z h c => c (cover z h)) m

end Bridge.Clean.Hop.Packing
