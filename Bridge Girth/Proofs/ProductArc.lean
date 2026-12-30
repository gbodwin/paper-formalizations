import BitUpper
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}

namespace Cut
open Dye
variable {I : Type} {color : P → I} {L : I → Nat → W → Prop} {r : P}
    {m t h B : Nat} {deleted : W → V → Prop}

/-- Each positive-length terminal route is represented by its m
nonterminal vertices. Endpoints may be any vertices on the row.
No direct source-to-sink edge is available. -/
structure Route (s : Rows P V) (E : Edge P V) (color : P → I) (L : I → Nat → W → Prop)
    (t : Nat) (r : P) (m : Nat) (v : Nat → V) (w : Nat → W) : Prop where
  pos : 0<m
  first : inc s r (v 0) ∧ L (color r) 0 (w 0)
  last : inc s r (v (m-1)) ∧ L (color r) (t-1) (w (m-1))
  next : ∀ i, i+1<m → ∃ q j, E q (v i) (v (i+1)) ∧ j+1<t ∧
    L (color q) j (w i) ∧ L (color q) (j+1) (w (i+1))

def Disjoint (L : I → Nat → W → Prop) :=
  ∀ ⦃c i j x⦄, L c i x → L c j x → i=j

theorem claim58 (d : Data E s ps vs) (a : Absolute E) (g : DAG E)
    (p : 0<t) (l : Disjoint L) {v : Nat → V} {w : Nat → W}
    (u : Route s E color L t r m v w) : m=t := by
  have suf : ∀ k i, i+k=m-1 → Travel (jumps E) (v i) (v (m-1)) k := by
    intro k
    induction k with
    | zero => intro i h;rw [show i=m-1 by omega];exact .nil _
    | succ k ih =>
      intro i h
      obtain ⟨q,_,e,_⟩ := u.next i (by omega)
      exact .step ⟨q,e⟩ (ih (i+1) (by omega))
  have step : ∀ i, i<m → inc s r (v i) ∧ L (color r) i (w i) := by
    intro i
    induction i with
    | zero => exact fun _ => u.first
    | succ i ih =>
      intro h
      obtain ⟨k,b⟩ := ih (by omega)
      obtain ⟨q,j,e,_,c,z⟩ := u.next i h
      have eq := canonical d a g k u.last.1 e (suf (m-1-(i+1)) _ (by omega))
      subst q
      have eq := l b c
      subst j
      exact ⟨(d.sys.support e).2,z⟩
  have := u.pos
  have := l (step (m-1) (by omega)).2 u.last.2
  omega

def Good (color : P → I) (L : I → Nat → W → Prop) (t : Nat)
    (deleted : W → V → Prop) (r : P) (x : V) :=
  ∀ j, j<t → ∃ y, L (color r) j y ∧ ¬deleted y x

def Connected (s : Rows P V) (E : Edge P V) (color : P → I) (L : I → Nat → W → Prop)
    (t : Nat) (deleted : W → V → Prop) (r : P) :=
  ∃ m v w, Route s E color L t r m v w ∧ ∀ i, i<m → ¬deleted (w i) (v i)

theorem lemma63 (d : Data E s ps vs) (p : 0<t)
    (enough : t ≤ mass (retained s (Good color L t deleted)) Prod.fst r) :
    Connected s E color L t deleted r := by
  let A := select (retained s (Good color L t deleted)) (fun z => z.1=r)
  let l := A.map Prod.snd
  have q : A.Nodup := sub.nodup (sub.nodup d.nd)
  have nd : l.Nodup := mapDistinct q
    (fun _ i _ j eq => Prod.ext ((sel.mp i).2.trans (sel.mp j).2.symm) eq)
  have hit : ∀ x∈l, inc s r x ∧ Good color L t deleted r x := by
    intro x i
    obtain ⟨⟨b,u⟩,m,rfl⟩ := List.mem_map.mp i
    have eq : b=r := (sel.mp m).2
    subst b
    exact sel.mp (sel.mp m).1
  obtain ⟨z,perm,up⟩ := ascending l (ix E s r) nd
    (fun x i y j => Link.same d (hit x i).1 (hit y j).1)
  have len : t≤z.length := by rw [perm.length_eq,List.length_map];exact enough
  let v := fun i => if a : i<z.length then z[i] else z[0]'(by omega)
  have atI : ∀ i, i<t → inc s r (v i) ∧ Good color L t deleted r (v i) := by
    intro i hi
    apply hit
    apply perm.mem_iff.mp
    dsimp [v]
    rw [dite_eq_left (show i<z.length by omega)]
    exact List.getElem_mem _
  have picks : ∀ i, ∃ y, i<t → L (color r) i y ∧ ¬deleted y (v i) := by
    intro i
    by_cases h : i<t
    · obtain ⟨y,t'⟩ := (atI i h).2 i h
      exact ⟨y,fun _ => t'⟩
    obtain ⟨y,_⟩ := (atI 0 p).2 0 p
    exact ⟨y,fun q => False.elim (h q)⟩
  let w := fun i => (picks i).choose
  have ok : ∀ i, i<t → L (color r) i (w i) ∧ ¬deleted (w i) (v i) :=
    fun i => (picks i).choose_spec
  refine ⟨t,v,w,⟨p,⟨(atI 0 p).1,(ok 0 p).1⟩,⟨(atI _ (by omega)).1,(ok _ (by omega)).1⟩,
    ?_⟩,fun i h => (ok i h).2⟩
  intro i h
  have lt : ix E s r (v i) < ix E s r (v (i+1)) := by
    have l1 : i<z.length := by omega
    have l2 : i+1<z.length := by omega
    dsimp [v]
    rw [dite_eq_left l1,dite_eq_left l2]
    exact List.pairwise_iff_getElem.mp up i (i+1) l1 l2 (by omega)
  refine ⟨r,i,?_,h,(ok _ (by omega)).1,(ok _ h).1⟩
  exact (d.compareIx (atI i (by omega)).1 (atI _ h).1 (Nat.le_of_lt lt)).resolve_left
    (fun eq => Nat.ne_of_lt lt (congrArg (ix E s r) eq))

end Cut
end Bridge.Clean.Offline
