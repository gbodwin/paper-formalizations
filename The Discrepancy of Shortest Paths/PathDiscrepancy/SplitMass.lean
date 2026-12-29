import PathDiscrepancy.TaggedMass
import PathDiscrepancy.Slices

namespace PathDiscrepancy.Window
open Finset Ordered
universe u v
variable {V : Type u} {I : Type v} {X R : Type*} [DecidableEq V] [DecidableEq X]
variable {P : Finset I} {S : Finset V} {l : V → ℕ} {d D : ℕ} {row : I → Finset V}
variable {f : V → X} {G : Finset (X × X)} {level : X → ℕ}

def ports (f : V → X) (e : V × V) := ((f e.1,false),(f e.2,true))

omit [DecidableEq V] [DecidableEq X] in
theorem ports_inj (inj : Set.InjOn f S) :
    Set.InjOn (ports f) (↑(S ×ˢ S) : Set (V × V)) := by
  intro e he j hj eq
  have a := mem_product.mp he
  have b := mem_product.mp hj
  exact Prod.ext (inj a.1 b.1 (congrArg (fun p => p.1.1) eq))
    (inj a.2 b.2 (congrArg (fun p => p.2.1) eq))

variable [Fintype X] [Field R] [LinearOrder R] [IsStrictOrderedRing R] {w : X → X → R}

def splitMass (R : Type*) [Field R] [LinearOrder R] (G : Finset (X × X)) (level : X → ℕ)
    (M B : ℕ) : Prop :=
  ∃ (d : X × Bool → X × Bool → R) (T : X × Bool → X × Bool → List (X × Bool)),
    (∀ x y, graph G level x y → 0 < d x y) ∧ (∀ x y, d x y = d y x) ∧
    (∀ x y, uniqueSimple (graph G level) d x y (T x y)) ∧
    (∃ Y ⊆ (univ : Finset (X × Bool)), ∀ c, M ≤ B * RMS.squares univ (vertexSet T) Y c) ∧
    (∃ Y ⊆ splitEdges univ G level, ∀ c, M ≤ B * RMS.squares univ (edgeSet T) Y c)

theorem split_mass (ext : RMS.LarsenSpectral.{u,v,_} R)
    (h : LayeredInput P S row l (4*d) D) (k C : ℕ) (size : 4*d ≤ 2^k)
    (many : S.card*(k+1) ≤ P.card) (degree : S.card*D ≤ C*(P.card*(4*d)))
    (pp : 0 < P.card) (pd : 0 < d)
    (v : Placed P S row l f G level w)
    (pos : ∀ x y, baseAdj G level x y → 0 < w x y)
    (sym : ∀ x y, w x y = w y x) (conn : ∀ x y, Reach (baseAdj G level) x y) :
    splitMass R G level (P.card*d^3) (4608*(16*(C+2)+2)^2) := by
  obtain ⟨a,T,pa,sa,ht,keep⟩ := all_split pos sym conn
  refine ⟨a,T,pa,sa,ht,?_,?_⟩
  · apply tagged ext h k C size many degree pp pd (ports f) (ports_inj v.inj)
      (fun z => (f z,false)) (fun _ hx _ hy eq => v.inj hx hy (congrArg Prod.fst eq))
      _ (fun _ _ => mem_univ _) (vertexSet T)
    intro i hi e he z hz
    obtain ⟨q,alongQ,unique,seen⟩ := v.slice h hi he
    simp only [ports,vertexSet,keep _ _ _ alongQ unique]
    simpa [lift] using seen z hz
  apply tagged ext h k C size many degree pp pd (ports f) (ports_inj v.inj)
    (fun z => (f z,f z)) (fun _ hx _ hy eq => v.inj hx hy (congrArg Prod.fst eq))
    _ (fun _ _ => by simp [splitEdges]) (edgeSet T)
  intro i hi e he z hz
  obtain ⟨q,alongQ,unique,seen⟩ := v.slice h hi he
  simp only [ports,edgeSet,keep _ _ _ alongQ unique,lift_incidence,internal_row]
  exact seen z hz

end PathDiscrepancy.Window
