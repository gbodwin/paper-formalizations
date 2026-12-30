import LinkCount
set_option autoImplicit false
namespace Bridge.Clean.Distance.Link
open scoped Classical
open Hop
variable {P V R : Type} {s : Scale R} {G : Graph V} {vs : List V} {x y z : V}
  {b : R} {i j m k n p h c d T : Nat} {U : List (V × V)} {J : Arcs}
variable {N : Naming vs}
variable {E : Edge P V} {A : P → P → Prop} {B : Rows P V} {ps : List P} {r : P}

open Hop.Packing
variable {C w L : Nat}

theorem sparse (u : DenseScale s) (dp : DP s (attained s) n p k)
    (fit : p≤n*n) (hn : 2≤n) (hp : 1≤p)
    (sys : Feasible true n p p T) (budget : p*p≤C*C*n) :
    T ≤ (22+8*C)*k := by
  have t := Hop.Gap.window sys budget
  have a := spineFloor u dp fit hp
  have b := Nat.mul_le_mul_left C (show n≤2*k by omega)
  rw [Nat.mul_left_comm] at b
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem additive (u : DenseScale s) (dp : DP s (attained s) n p k)
    (fit : p≤n*n) (hn : 2≤n) (sys : Feasible true n p p T)
    (ph : 0<h) (cap : T≤2^h) : T ≤ 2*(k+p)+2*allowance h*n := by
  obtain ⟨_,_,_,_,_,_,_,o,D,g,rfl,rfl,rfl⟩ := sys
  obtain ⟨t,a,⟨f,_,_,up⟩,b⟩ := packDAG D o (uncap D g) ph cap
  have dt := D.subsetRows a
  have safe := aligned dt.sys.orders o (fun j => (uncap D g j).restrictTo (inc t))
    f (fun _ _ _ e => up e.2.1 e.2.2 e.1)
  have := separated u dp fit (by omega) (Nat.le_refl _) dt o safe
  omega

open Lines in
theorem slopes (u : DenseScale s) (dp : DP s (attained s) n p k)
    (fit : p≤n*n) (hn : 2≤n) (sl : C*L ≤ w) (space : L*(2*w) ≤ n)
    (cap : C*w≤p) : C*w*L ≤ k+C*w := by
  have size : (ground n L w).length=n := by simp [ground,rectLen];omega
  have a := Link.separated (s:=s) (p:=p) (k:=k) u (by rw [size];exact dp)
    (by rw [size];exact fit) (by rw [size];omega) (by rw [rectLen];exact cap)
    (board sl n) Thick.natStrict.lift (Lines.separated _ _ _)
  simpa [Lines.rows,List.length_flatMap,List.map_const',List.sum_replicate_nat,rectLen] using a

end Bridge.Clean.Distance.Link
