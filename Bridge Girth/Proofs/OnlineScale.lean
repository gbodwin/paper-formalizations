import OnlineEstimate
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

theorem sparse (u : Estimate n p k) (hn : 2≤n) (sys : Feasible true n p p T)
    (budget : p*p≤C*C*n) : T ≤ (22+8*C)*k := by
  have t := Hop.Gap.window sys budget
  have a := u.spine
  have b := Nat.mul_le_mul_left C (show n≤2*k by omega)
  rw [Nat.mul_left_comm] at b
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem additive (u : Estimate n p k) (sys : Feasible true n p p T)
    (ph : 0<h) (cap : T≤2^h) : T ≤ 2*(k+p)+2*allowance h*n := by
  obtain ⟨_,_,_,_,_,_,_,o,D,g,rfl,rfl,rfl⟩ := sys
  obtain ⟨t,a,⟨f,_,_,up⟩,b⟩ := packDAG D o (uncap D g) ph cap
  have dt := D.subsetRows a
  have safe := aligned dt.sys.orders o (fun j => (uncap D g j).restrictTo (inc t))
    f (fun _ _ _ e => up e.2.1 e.2.2 e.1)
  have := u.sep dt o safe rfl (Nat.le_refl _)
  omega

open Lines in
theorem slopes (u : Estimate n p k)
    (sl : C*L ≤ width) (space : L*(2*width) ≤ n)
    (cap : C*width≤p) : C*width*L ≤ k+C*width := by
  have size : (ground n L width).length=n := by simp [ground,rectLen];omega
  have a := u.sep (board sl n) Thick.natStrict.lift (Lines.separated _ _ _) size
    (by rw [rectLen];exact cap)
  simpa [Lines.rows,List.length_flatMap,List.map_const',List.sum_replicate_nat,rectLen] using a

end Bridge.Clean.Distance.Online
