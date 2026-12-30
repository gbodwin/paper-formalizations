import OnlineBridge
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

theorem dagBack (hn : 0<n) (rp : GameValue n p k)
    (h : Cor47 n p T C) : T≤C*(k+p) := by
  obtain ⟨t,a,b⟩ := h
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (dagUpper hn rp a))

theorem fullRows (hn : 0<n) (rp : GameValue n p k) :
    ∃ (P : Type) (E : Edge P Nat) (A : P → P → Prop) (s : Rows P Nat) (ps : List P),
      Data E s ps (List.range n) ∧ Strict A ∧ Full s ps ∧ Separated E A ∧
      ps.length=p ∧ s.length=k+p ∧ Force (List.range n) k p [] [] := by
  obtain ⟨⟨P,E,A,s,ps,d,o,f,u,r⟩,g⟩ := optimum List.nodup_range (rangeLive hn) rp
  obtain ⟨t,e,j,w⟩ := fill d (List.mem_range.mpr hn)
  have up := g e o f u
  have eq : t.length=k+p := by omega
  have y := replay e o f (rangeLive hn)
  rw [u,eq,Nat.add_sub_cancel] at y
  exact ⟨_,_,_,_,_,e,o,j,f,u,eq,y⟩

theorem saturated (hn : 2≤n) (rp : GameValue n p k)
    (sys : Maximum true n p p T) (big : n*n≤p) (cap : p≤C*(n*n)) :
    k+p≤T ∧ T≤(4+4*C)*k ∧ Cor47 n p T 2 := by
  have a := truncate (rangeLive (by omega)) (by simp [Within]) List.nodup_nil
    List.nodup_nil rp.1 big
  have b := pairs a hn (Nat.le_refl _)
  have h := Nat.le_trans cap (Nat.mul_le_mul_left C b)
  rw [Nat.mul_left_comm] at h
  have z := area sys.1
  refine ⟨theorem44Upper (by omega) rp sys,?_,highRounds (by omega) (Nat.le_trans (Nat.mul_pos (show 0<n by omega) (show 0<n by omega)) big) big sys.1⟩
  rw [Nat.add_mul,Nat.mul_assoc];omega

theorem equivalence (hn : 2≤n) (hp : 1≤p) (fit : p≤n*n) (rp : GameValue n p k) :
    (T≤C*k → Cor47 n p T (2*C)) ∧ (Cor47 n p T C → T≤(5*C)*k) := by
  exact ⟨fun e => fromGame (by omega) hp rp
    (Nat.le_trans e (Nat.mul_le_mul_left _ (by omega))),toGame hn fit rp⟩

end Bridge.Clean.Distance.Online
