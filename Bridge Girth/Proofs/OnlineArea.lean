import OnlineDag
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

theorem area (sys : Feasible true n p p T) : T ≤ n*n+p := by
  obtain ⟨_,_,E,A,s,ps,vs,o,d,g,rfl,rfl,rfl⟩ := sys
  have law := Time.law d o (uncap d g 2) (Nat.le_refl _)
  let f := fun e : _ × _ => ∃ y, E e.1 e.2 y
  have live : count s f ≤ (square vs).length := by
    apply Time.Nest.Scale.Iter.byChoice (fun e a => e.2=a.1 ∧ E e.1 a.1 a.2)
      (sub.nodup d.nd)
    · intro e k
      obtain ⟨y,m⟩ := (sel.mp k).2
      exact ⟨(e.2,y),squareMem.mpr ⟨d.col _ (sel.mp k).1,d.col _ (d.sys.support m).2⟩,rfl,m⟩
    intro x y z a b
    exact Prod.ext (law.own a.2 b.2) (a.1.trans b.1.symm)
  have lastBound : count s (fun e => ¬f e) ≤ ps.length := by
    apply cardMap (f:=Prod.fst) (sub.nodup d.nd) _ (fun _ k => d.row _ (sel.mp k).1)
    rintro ⟨a,x⟩ i ⟨b,y⟩ j eq
    change a=b at eq
    subst b
    by_cases z : x=y
    · exact Prod.ext rfl z
    rcases d.sys.total (sel.mp i).1 (sel.mp j).1 z with k|k
    · exact ((sel.mp i).2 ⟨_,k⟩).elim
    exact ((sel.mp j).2 ⟨_,k⟩).elim
  rw [squareSize] at live
  have := part s f
  omega

theorem boundedGame (u : Within G vs) (b : B⊆G) (d : B.Nodup) (p : Nat) :
    Win vs (vs.length*vs.length) p G B := by
  induction p generalizing G B with
  | zero =>
    have cap : B⊆square vs := fun _ m => squareMem.mpr (u _ (b m))
    have t := d.length_le_of_subset cap
    rw [squareSize] at t
    exact t
  | succ p ih =>
    intro F x y o
    obtain ⟨H,a,_⟩ := smallReply o b
    exact ⟨H,a,ih o.inside a.legal a.nd⟩

theorem excessRounds (rp : GameValue n p k) (sys : Maximum true n p p T)
    (hn : 0<n) (big : C*(n*n)<p) : C*k<T := by
  have b := rp.2 _ (boundedGame (by simp [Within]) (List.Subset.refl _) List.nodup_nil p)
  rw [List.length_range] at b
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ b)
    (Nat.lt_of_lt_of_le big (sys.2 _ (seed true n p p hn)))

end Bridge.Clean.Distance.Online
