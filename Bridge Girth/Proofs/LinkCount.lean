import LinkEnds
set_option autoImplicit false
namespace Bridge.Clean.Distance.Link
open scoped Classical
open Hop
variable {P V R : Type} {s : Scale R} {G : Graph V} {vs : List V} {x y z : V}
  {b : R} {i j m k n p h c d T : Nat} {U : List (V × V)} {J : Arcs}
variable {N : Naming vs}
variable {E : Edge P V} {A : P → P → Prop} {B : Rows P V} {ps : List P} {r : P}

open Dye

theorem crossed (a : Data E B ps vs)
    {S : List (V × V)} (t : Trip G x y c m)
    (go : ∀ ⦃x y c⦄, G x y c → (x,y)∈S ∧ NextEdge E r x y)
    (lo : ix E B r x ≤ i) (hi : i < ix E B r y) (ij : i < j) :
    Skip E B S r i j := by
  induction t with
  | stay => omega
  | @go x z y c d m e _ ih =>
    obtain ⟨v,b⟩ := go e
    have step := Hop.unit a b
    by_cases eq : ix E B r x=i
    · exact ⟨x,⟨z,v,b.1⟩,by omega,by omega⟩
    exact ih (by omega) hi

theorem separated (u : DenseScale s) (dp : DP s (attained s) vs.length p k)
    (fit : p≤vs.length*vs.length) (hn : 0<vs.length) (limit : ps.length≤p)
    (a : Data E B ps vs) (o : Strict A) (safe : Separated E A) : B.length≤k+ps.length := by
  obtain ⟨S,budget,g⟩ := transfer u dp fit hn a.vertices (valid a o safe)
    (sub.nodup (gridND a.vertices a.vertices))
    (fun _ i => squareMem.mp (sel.mp i).1) (Nat.le_trans (goalsLe a) limit)
  have cov : Hop.Cover E B S 0 := by
    intro r x y e
    right
    obtain ⟨d,i,b⟩ := getSpan a e
    obtain ⟨c,m,t,price⟩ := segment (A:=A) (n:=vs.length) a b.1
      (k:=ix E B r d.2) (by omega)
    obtain ⟨z,l,h,j⟩ := g _ _ i _ _ t
    obtain ⟨f,w⟩ := a.sys.support b.1
    obtain ⟨_,rte⟩ := rigid (r:=r) a o safe (a.row _ f) (fun _ _ _ q => q.1) j
      (start f) w (by omega)
    obtain ⟨v,k⟩ := a.sys.support e
    exact crossed a rte (fun _ _ _ q => ⟨q.1.2,q.2.1⟩) (b.2 _ v).1
      (Nat.lt_of_lt_of_le (a.rise e) (b.2 _ k).2) (a.rise e)
  have m := Dye.mon (s:=ps) (fun r _ => Hop.localCount a cov r)
  rw [Time.Nest.totalMass a.labels a.row,Dye.scale,Dye.add,Dye.const,Nat.mul_one,
    Time.Nest.totalMass (l:=Hop.marks E B S) a.labels (fun z i => a.row z (sel.mp i).1)] at m
  have t := Hop.charge (S:=S) a o safe
  omega

end Bridge.Clean.Distance.Link
