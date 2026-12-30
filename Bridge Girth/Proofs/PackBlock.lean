import PackArm
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

open Time.Nest.Scale

def rev (E : Edge P V) : Edge P V := fun q x y => E q y x

theorem unrev {l : List P} {x y : V} (a : Run (rev E) l x y) :
    Run E l.reverse y x := by
  induction a with
  | nil => exact .nil
  | step e _ ih => rw [List.reverse_cons]; exact concatRun ih (.step e .nil)

theorem lastJump (D : Data E s ps vs) (o : Strict A) (bad : ¬Ranked E s) :
    ∃ r x y, E r x y ∧ ∀ ⦃q u v⦄, E q u v → q≠r → A q r := by
  let t := select ps (fun q => ∃ x y, E q x y)
  have mem : ∀ ⦃q u v⦄, E q u v → q ∈ t := fun _ _ _ e =>
    sel.mpr ⟨D.row _ (D.sys.support e).1,_,_,e⟩
  have ne : t≠[] := by
    intro z
    apply bad
    refine ⟨fun _ => 0,1,by simp,fun _ _ _ _ _ e => ?_⟩
    have := mem e; rw [z] at this; contradiction
  obtain ⟨r,m,h⟩ := latest o t ne
  obtain ⟨x,y,e⟩ := (sel.mp m).2
  exact ⟨_,_,_,e,fun _ _ _ u n => (h _ (mem u)).resolve_left n⟩

theorem uses {q : P} {l : List P} {x y : V} (a : Run E l x y) (m : q ∈ l) :
    ∃ u v, E q u v := by
  induction a with
  | nil => contradiction
  | step e _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,_,e⟩
    exact ih m

theorem overlap {S U : V → Prop} (a : s.length < 2*vol s S) (b : s.length < 2*vol s U) :
    ∃ z ∈ s, S z.2 ∧ U z.2 := by
  apply Classical.byContradiction
  intro no
  have e : vol s U ≤ count s (fun z => ¬ S z.2) :=
    weaker (fun z m q w => no ⟨z,m,w,q⟩)
  have u := part s (fun z => S z.2)
  unfold vol at *
  omega

theorem blocked (D : Data E s ps vs) (o : Strict A) (free : ∀ j, Free E A j)
    (ph : 0<h) (time : 1024*h*(h+1) < L) (rate : 2*L ≤ d) (cap : s.length ≤ 2^h) :
    ¬Tough E s ((8*h+4)*(L+1)+d) h := by
  intro hard
  obtain ⟨r,x,y,e,top⟩ := lastJump D o hard.2.1
  have pd : 0<d := by omega
  have i := arm (F:=E) D (.inl (by intros; assumption))
    (fun _ _ _ a => D.row _ (D.sys.support a).1) ph pd cap hard (D.sys.support e).1
  have j := arm (F:=rev E) D (.inr (fun _ _ _ a => a))
    (fun _ _ _ a => D.row _ (D.sys.support a).1) ph pd cap hard (D.sys.support e).2
  obtain ⟨a,b,ab,u,v⟩ := meet D.labels i j time rate
  obtain ⟨z,_,⟨l,c,n,_,la⟩,m,g,t,_,mb⟩ := overlap u v
  have path := concatRun c (unrev g)
  have nd : (l++m.reverse).Nodup := by
    refine List.nodup_append.mpr ⟨n,(List.reverse_perm m).nodup_iff.mpr t,?_⟩
    intro q w p w' eq
    subst p; exact ab q (la _ w).2 (mb _ (List.mem_reverse.mp w')).2
  apply block (Time.law D o (free ((l++m.reverse).length+2)) (by omega)) e path nd _ (by omega)
  intro q w
  obtain ⟨_,_,p⟩ := uses path w
  exact top p ((List.mem_append.mp w).elim (fun h => (la _ h).1)
    (fun h => (mb _ (List.mem_reverse.mp h)).1))

end Bridge.Clean.Hop.Packing
