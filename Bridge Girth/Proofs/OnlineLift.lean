import OnlinePairs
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

def send (N : Link.Naming vs) (e : P × V) := (e.1,N.name e.2)

def rename (N : Link.Naming vs) (E : Edge P V) : Edge P Nat :=
  fun r i j => ∃ x y, E r x y ∧ N.name x=i ∧ N.name y=j

theorem image (d : Data E s ps vs) (N : Link.Naming vs) :
    Data (rename N E) (s.map (send N)) ps (List.range vs.length) := by
  have eq : ∀ x∈vs, ∀ y∈vs, N.name x=N.name y → x=y := by
    intro x a y b h
    exact (N.undo _ a).symm.trans ((congrArg N.read h).trans (N.undo _ b))
  have left := fun {r x y} (e : E r x y) => d.col _ (d.sys.support e).1
  have right := fun {r x y} (e : E r x y) => d.col _ (d.sys.support e).2
  refine ⟨⟨?_,?_,?_,?_⟩,mapDistinct d.nd ?_,d.labels,List.nodup_range,?_,?_⟩
  · rintro r i ⟨x,y,e,rfl,z⟩
    have : y=x := eq _ (right e) _ (left e) z
    subst y;exact d.sys.irr e
  · rintro r i j k ⟨x,y,e,rfl,rfl⟩ ⟨a,b,f,m,rfl⟩
    have : a=y := eq _ (left f) _ (right e) m
    subst a;exact ⟨x,b,d.sys.trans e f,rfl,rfl⟩
  · rintro r i j ⟨x,y,e,rfl,rfl⟩
    exact ⟨List.mem_map.mpr ⟨_,(d.sys.support e).1,rfl⟩,
      List.mem_map.mpr ⟨_,(d.sys.support e).2,rfl⟩⟩
  · intro r i j a b n
    obtain ⟨⟨q,x⟩,m,u⟩ := List.mem_map.mp a
    obtain ⟨⟨r',y⟩,k,v⟩ := List.mem_map.mp b
    cases u;cases v
    exact (d.sys.total m k (fun f => n (congrArg N.name f))).imp
      (fun e => ⟨_,_,e,rfl,rfl⟩) (fun e => ⟨_,_,e,rfl,rfl⟩)
  · exact fun _ a _ b h => Prod.ext (Prod.mk.inj h).1
      (eq _ (d.col _ a) _ (d.col _ b) (Prod.mk.inj h).2)
  · intro i m
    obtain ⟨x,b,rfl⟩ := List.mem_map.mp m
    exact d.row x b
  intro i m
  obtain ⟨x,b,rfl⟩ := List.mem_map.mp m
  exact List.mem_range.mpr (N.fit _ (d.col _ b))

end Bridge.Clean.Distance.Online
