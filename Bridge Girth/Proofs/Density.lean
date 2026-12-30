import SamplingFinal
set_option autoImplicit false
namespace Bridge.Clean.Density
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
    {ps : List P} {vs : List V} {n p T b k : Nat} {o : Bool}

theorem automatic (hn : 0<n) (hp : 0<p) (opt : Maximum o n p k T) :
    max n p≤T :=
  Nat.max_le.mpr ⟨Origin.baseline hp opt,opt.2 p (seed o n p k hn)⟩

theorem regular (m : Mode o A) (d : Data E s ps vs)
    (dense : max vs.length ps.length≤s.length)
    (g : Girth E A b) (range : b≤if o then 4 else 7) :
    Preserved o vs.length ps.length b s.length :=
  lemma75 o m d (Nat.max_le.mp dense).1 (Nat.max_le.mp dense).2 g range

theorem sources (d : Data E s ps vs) (dense : max vs.length ps.length≤s.length)
    (g : Girth E All b) (range : b≤7) :
    Origin.SourceWitness false vs.length ps.length (b-1) s.length :=
  Origin.lemma77 d (Nat.max_le.mp dense).1 (Nat.max_le.mp dense).2 g range
end Bridge.Clean.Density
