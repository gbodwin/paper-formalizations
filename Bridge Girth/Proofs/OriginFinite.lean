import OriginCore
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

theorem baseline {o : Bool} (hp : 0<p) (opt : Maximum o n p k T) : n≤T := by
  let s := (List.range n).map (fun v => (0,v))
  let E : Edge Nat Nat := fun q x y => q=0 ∧ x<y ∧ y<n
  have i : ∀ q x, inc s q x ↔ q=0 ∧ x<n := by
    intro q x; simp [inc,s];omega
  let B : Nat → Nat → Prop := if o then (· < ·) else All
  have m : Mode o B := by
    cases o
    · rfl
    exact (show Strict (fun x y : Nat => x < y) from
      ⟨Nat.lt_irrefl,fun _ _ _ => Nat.lt_trans,fun _ _ => Nat.lt_or_gt_of_ne⟩)
  apply opt.2
  refine ⟨Nat,Nat,E,B,s,List.range p,List.range n,m,?_,?_,List.length_range,List.length_range,
    by simp [s]⟩
  · refine ⟨⟨?_,?_,?_,?_⟩,mapDistinct List.nodup_range (fun _ _ _ _ e => (Prod.mk.inj e).2),
      List.nodup_range,List.nodup_range,?_,?_⟩
    · unfold E;intros;omega
    · unfold E;intros;omega
    · intro q x y e;rw [i,i];unfold E at e;omega
    · intro q x y a b z;rw [i] at a b;unfold E;omega
    · rintro ⟨q,x⟩ a;exact List.mem_range.mpr (by have := (i q x).mp a;dsimp;omega)
    · rintro ⟨q,x⟩ a;exact List.mem_range.mpr ((i q x).mp a).2
  intro r l v e _ w
  exact w.diff 0 w.pos (((w.step 0 w.pos).1).trans w.river.1.symm)

theorem lemma67 (hn : 0<n) (hp : 0<p) (hk : k≤6) :
    ∃ T, Maximum false n p k T ∧ SourceWitness false n p k T := by
  obtain ⟨T,a,b⟩ := lemma10 false n p k hn hp hk
  have g := baseline hp a
  exact ⟨T,a,upgrade (by omega) g (a.2 p (seed false n p k hn)) b⟩

theorem lemma77 (d : Data E s ps vs) (nt : vs.length≤s.length) (pp : ps.length≤s.length)
    {b : Nat} (girth : Girth E All b) (range : b≤7) :
    SourceWitness false vs.length ps.length (b-1) s.length := by
  obtain ⟨Q,W,F,B,u,l,w,o,z,f,i,j,r,c,_,_⟩ := lemma75 false rfl d nt pp girth range
  have pos : 0<s.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le r.size.1 r.size.2) pp
  exact upgrade pos nt pp ⟨Q,W,F,B,u,l,w,o,z,f,i,j,r,c⟩

end Bridge.Clean.Origin
