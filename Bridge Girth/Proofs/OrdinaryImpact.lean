import OrdinaryComparison
set_option autoImplicit false
namespace Bridge.Clean.Strong.Compare
open Hop Hop.Core Distance Distance.Online
variable {P V R : Type} {s : Rows P V} {E : Edge P V} {ps : List P} {vs : List V}
  {A : P → P → Prop} {k n p T U B L D C m : Nat} {c : Scale R}

/-- In a DAG no route using only other labels can bypass any forward pair
on a river. This is the local implication needed for the acyclic argument. -/
theorem dagAbsolute (d : Data E s ps vs) (free : Free E All ps.length) (dag : DAG E) :
    Separated E (· ≠ ·) := by
  obtain ⟨f,up⟩ := dag
  intro r x y edge prior
  obtain ⟨l,v,e,xv,yv,ok⟩ := sequence prior
  have run : Walk E All r l v e := by
    refine ⟨?_,by rw [xv,yv];exact edge,fun i h => (ok i h).2,fun _ _ => trivial,
      fun i h => (ok i h).1⟩
    by_cases hl : l=0
    · subst l
      rw [xv] at yv
      subst y
      exact False.elim (d.sys.irr edge)
    omega
  obtain ⟨b,u,g,w,mn⟩ := shortestAt run
  apply uncap d free (b+1) (r:=r) (v:=u) (e:=g) (Nat.le_refl _)
  refine ⟨⟨w.pos,w.river,w.step,fun _ _ => trivial,w.diff⟩,w.simple d.sys.orders mn,?_⟩
  intro i j lt hj eq
  have back := (w.repeatBound d.sys.orders mn (c:=0) (by unfold Gap;intros;omega) lt hj eq).1
  have mono' : ∀ t, i ≤ t → t ≤ b → f (u i) ≤ f (u t) := by
    intro t
    induction t with
    | zero => intro a _;rw [show i=0 by omega];omega
    | succ t ih =>
      intro a h
      by_cases q : i=t+1
      · rw [q];exact Nat.le_refl _
      exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (up (w.step t h)))
  exact Nat.not_lt.mpr (mono' (j+1) (by omega) hj) (up back)

theorem everyOrder (d : Data E s ps vs) (free : Free E All ps.length) (dag : DAG E)
    (o : Strict A) : ∀ r, SplitFreeAt E A r := by
  apply (splitIff d.sys.orders o).mpr
  intro r x y e h
  apply dagAbsolute d free dag e
  clear e
  induction h with
  | same => exact .same
  | step _ before jump ih =>
    exact .step ih (fun eq => o.irr _ (eq ▸ before)) jump

/-- The order in this presentation may be chosen arbitrarily. The freedom
test quantifies over all arc labels regardless of the order. -/
def OrdinaryDAG (n p T : Nat) :=
  ∃ (P V : Type) (E : Edge P V) (A : P → P → Prop) (s : Rows P V)
    (ps : List P) (vs : List V), Data E s ps vs ∧ Strict A ∧ Full s ps ∧
      DAG E ∧ Free E All p ∧ vs.length=n ∧ ps.length=p ∧ s.length=T

theorem dagComparison (a : OrdinaryDAG n p T) (b : Opt n p B) : T ≤ B := by
  obtain ⟨P,V,E,A,s,l,u,d,o,f,g,h,rfl,rfl,rfl⟩ := a
  exact b.2 _ ⟨P,V,E,A,s,l,u,d,o,f,everyOrder d h g o,rfl,rfl,rfl⟩

theorem via42 (premise : ∃ j, OrdinaryDAG n p j ∧ U ≤ C*j)
    (b : Opt n p B) : U ≤ C*B := by
  obtain ⟨_,a,h⟩ := premise
  exact Nat.le_trans h (Nat.mul_le_mul_left C (dagComparison a b))

/-- The independent numerical proof has no Corollary 42 premise. -/
theorem hierarchy (hn : 0<n) (hp : 0<p) :
    ∃ U B, InfiniteMax false n p U ∧ Opt n p B ∧ U ≤ 396*B := by
  obtain ⟨U,_,u⟩ := maximumExists false n p p hn
  obtain ⟨B,b⟩ := existsOpt hn p
  exact ⟨U,B,u,b,infiniteComparison hn hp u b⟩

theorem acyclicOrderedComparison (hn : 0<n) (hp : 0<p) (ordinary : InfiniteMax false n p U) :
    ∃ j, AcyclicSize n p j ∧ Admits n p j ∧ U ≤ 792*j := by
  obtain ⟨B,b⟩ := existsOpt hn p
  obtain ⟨j,dag,w,h⟩ := corollary47 hn hp b.1
  have := infiniteComparison hn hp ordinary b
  exact ⟨j,dag,w,by omega⟩

theorem onlineComparison (hn : 2≤n) (hp : 0<p) (fit : p≤n*n)
    (ordinary : InfiniteMax false n p U) (rp : GameValue n p k) : U ≤ 1980*k := by
  obtain ⟨_,b⟩ := existsOpt (by omega : 0<n) p
  have := infiniteComparison (by omega) hp ordinary b
  have := lemma45 hn fit rp b.1
  omega

theorem distanceComparison (hn : 2≤n) (hp : 0<p) (fit : p≤n*n)
    (ordinary : InfiniteMax false n p U) (u : DenseScale c) (dp : DP c (attained c) n p m) :
    U ≤ 1980*m := by
  obtain ⟨_,b⟩ := existsOpt (by omega : 0<n) p
  have := infiniteComparison (by omega) hp ordinary b
  have := lemma35 u hn fit dp b.1
  omega
end Bridge.Clean.Strong.Compare
