import ProductScale
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
variable {C : List (Link P V W)} {a u : Node P V W}
open Hop Hop.Core Distance Distance.Online
variable {d n J T q m v B l : Nat}

def Instance (T N t price : Nat) :=
  ∃ (P V W : Type) (G : Node P V W → Node P V W → Prop) (ds : List P), Gap G ds T N t price

theorem fromRegular (D : Data E s ps vs) (a : Absolute E) (g : DAG E)
    (pn : 0<n) (b : Bounds s ps vs n T d) :
    Instance T (vs.length*d) (depth d) (chargeGoal (vs.length*d) (depth d)) := by
  obtain ⟨f,pts,_,covered,counted⟩ := cover D (by have := b.big;omega) b.size b.low
  obtain ⟨L,l,h,sup⟩ := layers b.big
  obtain ⟨del,ds,_,q⟩ := construct D a g (deep b.big).1 covered l h rfl b.high
    List.nodup_range sup (n:=T) (by simpa using b.fit)
    (margin pn b.many b.few b.big counted)
  simp only [List.length_range] at q
  exact ⟨_,_,_,_,_,q⟩

theorem product (pn : 0<n) (opt : Offline.Opt n n T) (large : 2^40*n≤T) :
    ∃ N t, 4^16≤N ∧ 0<t ∧ T≤524288*(n*((n.log2+1)*t)) ∧
      Instance T N t (chargeGoal N t) := by
  obtain ⟨J,u,v,h⟩ := Offline.corollary42 pn pn opt.1
  have jt := opt.2 _ v
  obtain ⟨P,V,E,A,s,ps,vs,D,_,_,g,f,nv,np,nj⟩ := u
  rw [← np] at f
  have a := Strong.Compare.dagAbsolute D f g
  obtain ⟨r,qs,us,d,z,_,_,rr,rv,_⟩ := Offline.regularize D (by omega) a
  rw [nv,nj] at rv
  rw [np,nj] at rr
  have b := bounds d rr rv pn jt h large
  have dag : DAG (induced E r) := by
    obtain ⟨rank,y⟩ := g
    exact ⟨fun x => rank x.1,fun _ _ _ e => y e.2.2⟩
  have nv' := rv.size.1
  have lo := Nat.mul_le_mul_right (J/(128*n)) (show 1≤us.length from nv')
  rw [Nat.one_mul] at lo
  exact ⟨_,_,Nat.le_trans b.big lo,(deep b.big).1,b.score,fromRegular d z dag pn b⟩
end Bridge.Clean.Network
