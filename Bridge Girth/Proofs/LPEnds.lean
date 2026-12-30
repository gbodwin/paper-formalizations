import LinearRoot
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}

def Valid (xs : List X) (B : R) (fs : List (Form X R)) (u : Env X R) :=
  (∀ x∈xs, 0≤u x ∧ u x≤B) ∧ ∀ f∈fs, 0≤f u

theorem ends (q : Q B) (lin : ∀ f∈fs, Linear (x::xs) f) :
    ∃ L : List (Form X R), (∀ g∈L, Linear xs g) ∧
      ∀ u, Valid (x::xs) B fs u → ∃ a b, (∃ i∈L, a=i u) ∧ (∃ j∈L, b=j u) ∧ a≤u x ∧ u x≤b ∧
        ∀ z, a≤z → z≤b → Valid (x::xs) B fs (put x u z) := by
  induction fs with
  | nil =>
    refine ⟨[fun _ => 0,fun _ => B],?_,?_⟩
    · intro g m
      simp at m
      rcases m with rfl|rfl
      · exact .fixed Q.zero
      exact .fixed q
    intro u v
    refine ⟨0,B,⟨_,.head _,rfl⟩,⟨_,.tail _ (.head _),rfl⟩,(v.1 _ (.head _)).1,
      (v.1 _ (.head _)).2,fun z l h => ⟨?_,by simp⟩⟩
    intro y t
    by_cases e : y=x
    · simpa [put,e] using And.intro l h
    simpa [put,e] using v.1 y t
  | cons f fs ih =>
    obtain ⟨L,m,t⟩ := ih (fun _ h => lin _ (.tail _ h))
    obtain ⟨g,p,r⟩ := root (lin f (.head _))
    refine ⟨g::L,fun y h => by rcases List.mem_cons.mp h with rfl|j;exact p;exact m _ j,?_⟩
    intro u e
    obtain ⟨a,b,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,c,d,h⟩ := t u ⟨e.1,fun _ s => e.2 _ (.tail _ s)⟩
    have back : put x u (u x)=u := by funext y;unfold put;split <;> grind
    obtain ⟨w,z,l,k,s,a,b,y,o⟩ := r u _ _ _ c d (by rw [back];exact e.2 _ (.head _))
    refine ⟨w,z,?_,?_,a,b,?_⟩
    · exact l.elim (fun a => ⟨i,.tail _ hi,a⟩) (fun a => ⟨_,.head _,a⟩)
    · exact k.elim (fun a => ⟨j,.tail _ hj,a⟩) (fun a => ⟨_,.head _,a⟩)
    intro n lo up
    have ok := h n (by grind) (by grind)
    refine ⟨ok.1,?_⟩
    intro u t
    rcases List.mem_cons.mp t with rfl|m
    · exact o n lo up
    exact ok.2 _ m

theorem improve (q : Q B) (lin : ∀ f∈fs, Linear (x::xs) f) (obj : Linear (x::xs) f) :
    ∃ L : List (Form X R), (∀ g∈L, Linear xs g) ∧
      ∀ u, Valid (x::xs) B fs u → ∃ g∈L, Valid (x::xs) B fs (put x u (g u)) ∧
        f u≤f (put x u (g u)) := by
  obtain ⟨L,m,t⟩ := ends q lin
  obtain ⟨c,r,_,_,e⟩ := split obj
  refine ⟨L,m,?_⟩
  intro u h
  obtain ⟨a,b,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,l,w,d⟩ := t u h
  have back : put x u (u x)=u := by funext y;unfold put;split <;> grind
  by_cases p : 0≤c
  · exact ⟨j,hj,d _ (by grind) (by grind),by simpa only [back] using rising (e u) p w⟩
  exact ⟨i,hi,d _ (by grind) (by grind),by simpa only [back] using falling (e u) (by grind) l⟩
end Bridge.Clean.LP
