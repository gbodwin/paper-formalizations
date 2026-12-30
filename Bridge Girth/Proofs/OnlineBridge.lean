import OnlineArea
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

def Cor47 (n p T C : Nat) := ∃ j, AcyclicSize n p j ∧ T≤C*j

theorem fromGame (hn : 0<n) (hp : 0<p) (rp : GameValue n p k)
    (h : T≤C*(k+p)) : Cor47 n p T (2*C) := by
  obtain ⟨i,a,e⟩ := dagNear hn rp
  obtain ⟨j,b,w⟩ := dagLine hn hp
  by_cases q : i≤j
  · refine ⟨_,b,Nat.le_trans h ?_⟩
    rw [Nat.mul_comm 2,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨_,a,Nat.le_trans h ?_⟩
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem toGame (hn : 2≤n) (fit : p≤n*n) (rp : GameValue n p k)
    (h : Cor47 n p T C) : T≤(5*C)*k := by
  obtain ⟨_,a,e⟩ := h
  have b := dagUpper (by omega) rp a
  have j := pairs rp.1 hn fit
  rw [Nat.mul_comm 5,Nat.mul_assoc]
  exact Nat.le_trans e (Nat.mul_le_mul_left _ (by omega))

theorem highRounds (hn : 0<n) (hp : 0<p) (big : n*n≤p)
    (sys : Feasible true n p p T) : Cor47 n p T 2 := by
  obtain ⟨t,b,_⟩ := dagLine hn hp
  refine ⟨t,b,?_⟩
  obtain ⟨P,V,E,A,s,ps,vs,d,_,f,_,_,_,rfl,rfl⟩ := b
  have g : ps.length≤s.length := by
    apply Time.Nest.Scale.Iter.byChoice (fun r v => r=v.1) d.labels
    · intro r m
      obtain ⟨x,u⟩ := f r m
      exact ⟨(r,x),u,rfl⟩
    exact fun _ _ _ i j => i.trans j.symm
  have := area sys
  omega

theorem theorem44Upper (hn : 0<n) (rp : GameValue n p k)
    (sys : Maximum true n p p T) : k+p≤T := by
  have a := rp.2 _ (lemma46 List.nodup_range (by rw [List.length_range];exact sys)).2
  have := sys.2 _ (seed true n p p hn)
  omega

theorem onlineToDP (u : DenseScale c) (hn : 0<n) (fit : p≤n*n)
    (rp : GameValue n p k) (dp : DP c (attained c) n p m) : k≤m :=
  rp.2 _ (transfer u List.nodup_range (by rw [List.length_range];exact hn)
    (by rw [List.length_range];exact dp) (by rw [List.length_range];exact fit))

end Bridge.Clean.Distance.Online
