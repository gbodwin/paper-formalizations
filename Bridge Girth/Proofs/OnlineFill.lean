import OnlineBands
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}
open Dye
variable {rs : List P}
variable {M U W : Arcs} {a₀ b₀ : Nat}
variable {N : Link.Naming vs} {c : Scale R} {C L h width : Nat}
open Hop.Packing

def Full (s : Rows P V) (ps : List P) := ∀ r∈ps, ∃ x, inc s r x

theorem fill (d : Data E s ps vs) (a : x∈vs) :
    ∃ t, Data E t ps vs ∧ Full t ps ∧ s.length≤t.length := by
  let f := fun q => ¬∃ y, inc s q y
  let b := (select ps f).map (fun q => (q,x))
  let u := b++s
  have mb : ∀ q y, inc u q y ↔ ((q∈ps ∧ f q) ∧ x=y) ∨ inc s q y := by
    intro q y
    simp [inc,u,b,and_assoc];grind
  have nd : u.Nodup := by
    refine List.nodup_append.mpr ⟨mapDistinct (sub.nodup d.labels)
      (fun _ _ _ _ h => (Prod.mk.inj h).1),d.nd,?_⟩
    intro j m k l eq
    subst k
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
    exact (sel.mp h).2 ⟨_,l⟩
  have add : ∀ q y, inc s q y → inc u q y := fun q y h => (mb q y).mpr (.inr h)
  refine ⟨u,⟨⟨d.sys.irr,d.sys.trans,?_,?_⟩,nd,d.labels,d.vertices,?_,?_⟩,?_,
    by simp [u]⟩
  · intro q y z e
    exact ⟨add _ _ (d.sys.support e).1,add _ _ (d.sys.support e).2⟩
  · intro q y z i j n
    rcases (mb q y).mp i with ⟨⟨_,b⟩,rfl⟩|m <;> rcases (mb q z).mp j with ⟨⟨_,c⟩,eq⟩|k
    · contradiction
    · exact (b ⟨_,k⟩).elim
    · exact (c ⟨_,m⟩).elim
    exact d.sys.total m k n
  · rintro ⟨q,y⟩ i
    exact ((mb q y).mp i).elim (fun m => m.1.1) (d.row _)
  · rintro ⟨q,y⟩ i
    rcases (mb q y).mp i with ⟨_,rfl⟩|m
    · exact a
    exact d.col _ m
  intro q h
  by_cases j : ∃ y, inc s q y
  · obtain ⟨y,m⟩ := j;exact ⟨_,add _ _ m⟩
  exact ⟨x,(mb q x).mpr (.inl ⟨⟨h,j⟩,rfl⟩)⟩

end Bridge.Clean.Distance.Online
