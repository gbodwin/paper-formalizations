import FiniteCycle
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap.Short
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l j : List P}
  {R : P → V → Prop}
open scoped Classical

/-- Up to h hyperedge steps avoiding the parent star. -/
def ball (R : P → V → Prop) (t : P) (x : V) (h : Nat) (z : V) :=
  ∃ l, Run (link R) l x z ∧ t∉l ∧ l.length ≤ h

def branch (R : P → V → Prop) (x : V) (h : Nat) (t : P) (z : V) :=
  ∃ y, link R t x y ∧ x≠y ∧ ball R t y h z

theorem avoids (ban : Ban R d) (lo : h≤d) (e : link R t x y)
    (ne : x≠y) (m : R a x) (run : Run (link R) l y z) (nt : t∉l) (le : l.length≤h) :
    a∉l := by
  intro i
  obtain ⟨i,j,u,v,rfl,g,c,_⟩ := cutRun run i
  have s := concatRun g (Run.step (show link R a u x from ⟨c.1,m⟩) .nil)
  simp only [List.mem_append,List.mem_cons,not_or,List.length_append,List.length_cons] at nt le
  exact ne (ban e (revPath s) (by simp [nt.1,nt.2.1]) (by simp;omega))

theorem grow (ban : Ban R d) (lo : h≤d) (m : R a x) (ne : a≠t)
    (z' : branch R x h t z) : ball R a x (h+1) z := by
  obtain ⟨y,e,g,l,w,n,size⟩ := z'
  exact ⟨_,.step e w,by simp [ne,avoids ban lo e g m w n size],by simp;omega⟩

theorem disjoint (ban : Ban R d) (lo : 2*h+1≤d)
    (i : branch R x h t z) (j : branch R x h a z) : t=a := by
  obtain ⟨y,e,g,l,w,n,size⟩ := i
  obtain ⟨u,c,f,k,v,b,len⟩ := j
  apply Classical.byContradiction
  intro ne
  have nt := avoids ban (by omega : h≤d) c f e.1 v b len
  have q := concatRun (Run.step c v) (revPath w)
  exact g (ban e q (by simp [ne,n,nt]) (by simp;omega))

variable {pool : List X} {L : X → V} {J : X → P}

theorem one {l : List X} (nd : l.Nodup) {U : X → Prop}
    (uniq : ∀ i∈l, ∀ j∈l, U i → U j → i=j) : count l U ≤ 1 := by
  apply cardMap (f:=fun _ => ()) (sub.nodup nd) [()] (by simp)
  exact fun i m j n _ => uniq i (sel.mp m).1 j (sel.mp n).1 (sel.mp m).2 (sel.mp n).2

theorem unionBound (I : List X) (nd : I.Nodup) (M : X → V → Prop) (B : V → Prop)
    (contain : ∀ i∈I, ∀ z, M i z → B z)
    (apart : ∀ i∈I, ∀ j∈I, ∀ z, M i z → M j z → i=j)
    (lo : ∀ i∈I, n ≤ count vs (M i)) :
    I.length*n ≤ count vs B := by
  have l := mon (s:=I) (f:=fun _ => n)
    (g:=fun i => total vs (fun z => flag (M i z))) (fun i m => by rw [flags];exact lo i m)
  rw [Dye.const,swap] at l
  apply Nat.le_trans l
  rw [←flags]
  apply mon
  intro z _
  rw [flags]
  by_cases m : B z
  · rw [show flag (B z)=1 by simp [flag,m]]
    exact one nd (fun i a j b => apart i a j b z)
  have no : ∀ i∈I, ¬M i z := fun i a b => m (contain i a z b)
  rw [←flags,Time.Trace.zeroSum (fun i a => by simp [flag,no i a])]
  exact Nat.zero_le _

end Bridge.Clean.Hop.Gap.Short
