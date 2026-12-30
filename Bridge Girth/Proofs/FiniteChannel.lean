import FiniteExpansion
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap.Short
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l j : List P}
  {R : P → V → Prop}
open scoped Classical

theorem stepCost (L : Time.Law E A s k) (hk : 3≤k)
    (act : active F f q t x) (m : joint s q t y) :
    ∃ l : List P, l.length=2 ∧ Run (channel s E q f) l x y ∧ ∀ a∈l, now A t a := by
  obtain ⟨red,a,blue,g⟩ := act
  obtain ⟨i,_,B,_⟩ := g.acore
  obtain ⟨w,c,early⟩ := g.longer
  have xw : E a x w := by
    have wt := early _ g.n
    have ne : x ≠ w := fun e => L.sys.irr (e ▸ wt : E t w w)
    exact (L.sys.total g.m.2 c.1 ne).resolve_right (fun e => distinct L g.atime (L.own e wt))
  have all : ∀ u, joint s q a u → E a u w :=
    fun _ z => (Six.span L hk g ⟨B.1,c,B.2.2.1,xw⟩ z).2
  exact ⟨[a,t],rfl,.step (.inl ⟨blue,g.m,all⟩) (.step (.inr ⟨red,m,early⟩) .nil),
    by intro p u; rcases List.mem_cons.mp u with rfl|u
       · exact .inr g.atime
       exact .inl (List.mem_singleton.mp u)⟩


theorem travel (L : Time.Law E A s k) (hk : 3≤k)
    (w : Run (link (active F f q)) l x y) (old : ∀ i∈l, A i t) :
    ∃ j, j.length = 2*l.length ∧ Run (channel s E q f) j x y ∧ ∀ i∈j, A i t := by
  induction w with
  | nil => exact ⟨[],rfl,.nil,by simp⟩
  | @step a l x z y e _ ih =>
    obtain ⟨u,n,g,c⟩ := stepCost L hk e.1 (touched e.2)
    obtain ⟨v,m,h,p⟩ := ih (fun i a => old i (.tail _ a))
    refine ⟨u++v,by simp only [List.length_append,List.length_cons,n,m];omega,concatRun g h,?_⟩
    intro i t'
    rcases List.mem_append.mp t' with u'|v'
    · rcases c i u' with rfl|b
      · exact old _ (.head _)
      exact L.ord.trans _ _ _ b (old _ (.head _))
    exact p i v'

theorem forbidden (L : Time.Law E A s k) (hk : 3≤k)
    (w : Run (link (active F f q)) l x y) (old : ∀ i∈l, A i t)
    (e : E t x y) (lim : 2*l.length+1 ≤ k) : False := by
  obtain ⟨j,m,g,u⟩ := travel L hk w old
  obtain ⟨i,sub',n,p⟩ := compress g
  have r : Run E i x y := by
    clear w old e g sub' n u
    induction p with
    | nil => exact .nil
    | step a _ ih => exact .step (edge a) ih
  have z := n.length_le_of_subset sub'
  exact Scale.block L e r n (fun a m => u a (sub' m)) (by omega)

theorem highGirth (D : Data E s ps vs) (o : Strict A)
    (free : Free E A k) (hk : 3≤k) (size : 2*d+1≤k) (F : Levels s E A b h)
    (f : P → Nat) (q : P) : Ban (active F f q) d := by
  have L := Time.law D o free (by omega)
  apply cycle o
  intro t x y l e p r lim
  apply Classical.byContradiction
  intro ne
  rcases D.sys.total (touched e.1).2 (touched e.2).2 ne with a|a
  · exact forbidden L hk p r a (by omega)
  exact forbidden L hk (revPath p) (fun i m => r i (List.mem_reverse.mp m)) a
    (by rw [List.length_reverse];omega)

end Bridge.Clean.Hop.Gap.Short
