import OnlineFill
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
open Hop.Core
abbrev GameValue (n p k : Nat) := RP (List.range n) p k

def AcyclicSize (n p T : Nat) :=
  ∃ (P V : Type) (E : Edge P V) (A : P → P → Prop) (s : Rows P V) (ps : List P) (vs : List V),
    Data E s ps vs ∧ Strict A ∧ Full s ps ∧ DAG E ∧ Free E A p ∧
    vs.length=n ∧ ps.length=p ∧ s.length=T

theorem rangeLive (hn : 0<n) : List.range n≠[] :=
  List.ne_nil_of_mem (List.mem_range.mpr hn)

theorem dagUpper (hn : 0<n) (rp : GameValue n p k) (b : AcyclicSize n p T) :
    T≤k+p := by
  obtain ⟨P,V,E,A,s,ps,vs,d,o,_,⟨f,u⟩,g,rfl,rfl,rfl⟩ := b
  obtain ⟨N⟩ := Link.naming hn
  have sep := aligned d.sys.orders o (uncap d g) f u
  have t := (exactGame List.nodup_range (rangeLive hn)).mp rp.1 (image d N) o
    (transport d N sep) rfl
  simpa using t

theorem dagNear (hn : 0<n) (rp : GameValue n p k) :
    ∃ t, AcyclicSize n p t ∧ k+p≤t+(n-1) := by
  obtain ⟨⟨P,E,A,s,ps,d,o,f,u,r⟩,_⟩ := optimum List.nodup_range (rangeLive hn) rp
  obtain ⟨K,a,b,g⟩ := dagKeep d o f
  obtain ⟨t,e,j,w⟩ := fill (d.filtered K) (List.mem_range.mpr hn)
  rw [List.length_range] at g
  exact ⟨_,⟨_,_,_,_,_,_,_,e,o,j,a,sepFree b,List.length_range,u,rfl⟩,by omega⟩

def line (n : Nat) (q x y : Nat) := q=0 ∧ x<y ∧ y<n

theorem dagLine (hn : 0<n) (hp : 0<p) : ∃ t, AcyclicSize n p t ∧ n≤t := by
  let l := (List.range n).map (Prod.mk 0)
  have m : ∀ r x, inc l r x ↔ r=0 ∧ x<n := by
    intro r x
    simp [inc,l,eq_comm,and_comm];grind
  have d : Data (line n) l (List.range p) (List.range n) := by
    refine ⟨⟨?_,?_,?_,?_⟩,mapDistinct List.nodup_range (fun _ _ _ _ e => (Prod.mk.inj e).2),
      List.nodup_range,List.nodup_range,?_,?_⟩
    · unfold line;intros;omega
    · unfold line;intros;omega
    · intro r x y h
      rw [m,m];unfold line at h;omega
    · intro r x y a b z
      rw [m] at a b;unfold line;omega
    · rintro ⟨r,x⟩ a;exact List.mem_range.mpr (by have := (m r x).mp a;dsimp;omega)
    · rintro ⟨r,x⟩ a;exact List.mem_range.mpr ((m r x).mp a).2
  obtain ⟨t,e,j,w⟩ := fill d (List.mem_range.mpr hn)
  have f : Free (line n) earlier p := by
    intro r i v q _ h
    have a := h.river.1
    have b := h.prior 0 h.pos
    unfold earlier at b;omega
  exact ⟨_,⟨_,_,_,_,_,_,_,e,strict,j,⟨id,fun _ _ _ a => a.2.1⟩,
    f,List.length_range,List.length_range,rfl⟩,by simpa [l] using w⟩

end Bridge.Clean.Distance.Online
