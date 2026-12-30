import BranchLP
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}

theorem none (l : Linear ([] : List X) f) (u v : Env X R) : f u=f v := by
  generalize he : ([] : List X) = t at l
  induction l with
  | fixed => rfl
  | var h => subst t;cases h
  | add _ _ a b => grind
  | mul _ _ a => grind

theorem branch (nd : x∉xs) (q : Q B) (lin : ∀ i∈fs, Linear (x::xs) i)
    (obj : Linear (x::xs) f) (m : Linear xs g)
    (step : ∀ {hs : List (Form X R)} {h : Form X R},
      (∀ i∈hs, Linear xs i) → Linear xs h → Optimal (Valid xs B hs) xs h) :
    Optimal (fun v => ∃ u, v=expand x g u ∧ Valid (x::xs) B fs v) (x::xs) f := by
  have sub : ∀ i∈reduce x g B fs, Linear xs i := by
    simp only [reduce,List.forall_mem_cons,List.forall_mem_map]
    exact ⟨m,.add (.fixed q) (.mul Q.one.neg m),fun i h => plug (lin i h) m⟩
  have opt := step (hs:=reduce x g B fs) (h:=f ∘ expand x g) sub (plug obj m)
  rintro ⟨_,u,rfl,h⟩
  obtain ⟨v,p,z,b⟩ := opt ⟨u,(down nd).mpr h⟩
  refine ⟨expand x g v,⟨_,rfl,(down nd).mp p⟩,?_,?_⟩
  · intro y i
    rcases List.mem_cons.mp i with rfl|j
    · simpa [expand,put] using value m z
    have n : y≠x := fun e => nd (e ▸ j)
    simpa [expand,put,n] using z y j
  rintro _ ⟨w,rfl,t⟩
  exact b _ ((down nd).mpr t)

theorem optimum (nd : xs.Nodup) (q : Q B) (lin : ∀ i∈fs, Linear xs i)
    (obj : Linear xs f) : Optimal (Valid xs B fs) xs f := by
  induction xs generalizing fs f with
  | nil =>
    rintro ⟨u,h⟩
    exact ⟨u,h,by simp,fun v _ => by rw [none obj v u];exact Std.IsPreorder.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    obtain ⟨L,m,t⟩ := improve q lin obj
    let P := fun g v => ∃ u, v=expand x g u ∧ Valid (x::xs) B fs v
    have ok : ∀ g∈L, Optimal (P g) (x::xs) f :=
      fun g a => branch n q lin obj (m g a) (fun l k => ih d l k)
    rintro ⟨v,h⟩
    obtain ⟨j,b,p,_⟩ := t v h
    obtain ⟨u,⟨_,_,_,_,a⟩,r,best⟩ := finite ok ⟨_,j,b,v,rfl,p⟩
    refine ⟨u,a,r,?_⟩
    intro w l
    obtain ⟨g,e,i,z⟩ := t w l
    exact Std.IsPreorder.le_trans _ _ _ z (best _ ⟨_,e,w,rfl,i⟩)
end Bridge.Clean.LP
