import PathDiscrepancy.ArcPaths
import PathDiscrepancy.SplitMass

/-! Arc columns are individually signable. Only forward internal arcs
are retained in the hard restriction. -/
namespace PathDiscrepancy.Window
open Finset Ordered PathDiscrepancy.Directed

theorem forward_iff {X : Type*} (x : X) (p : List X) :
    ((x,false),(x,true)) ∈ pairs (lift p) ↔ x ∈ p := by
  induction p with
  | nil => simp [lift,pairs]
  | cons y q ih =>
    cases q with
    | nil => simp [lift,pairs]
    | cons z r =>
      change ((x,false),(x,true)) ∈ ( ((y,false),(y,true)) ::
        ((y,true),(z,false)) :: pairs (lift (z::r))) ↔ x ∈ y::z::r
      simp only [List.mem_cons,ih,Prod.mk.injEq]
      simp

universe u v
variable {V : Type u} {I : Type v} {X R : Type*} [DecidableEq V] [DecidableEq X]
variable {P : Finset I} {S : Finset V} {l : V → ℕ} {d D : ℕ} {row : I → Finset V}
variable {f : V → X} {G : Finset (X × X)} {level : X → ℕ}

variable [Fintype X] [Field R] [LinearOrder R] [IsStrictOrderedRing R] {w : X → X → R}

def arcMass (R : Type*) [Field R] [LinearOrder R] (G : Finset (X × X)) (level : X → ℕ)
    (M B : ℕ) : Prop :=
  ∃ (d : X × Bool → X × Bool → R) (T : X × Bool → X × Bool → List (X × Bool)),
    (∀ x y, graph G level x y → 0 < d x y) ∧ (∀ x y, d x y = d y x) ∧
    (∀ x y, uniqueSimple (graph G level) d x y (T x y)) ∧
    (∃ Y ⊆ (univ : Finset (X × Bool)), ∀ c, M ≤ B * RMS.squares univ (vertexSet T) Y c) ∧
    (∃ Y ⊆ oriented (graph G level), ∀ c, M ≤ B * RMS.squares univ (fun e : (X × Bool) × (X × Bool) => (pairs (T e.1 e.2)).toFinset) Y c)

theorem arc_mass (ext : RMS.LarsenSpectral.{u,v,_} R)
    (h : LayeredInput P S row l (4*d) D) (k C : ℕ) (size : 4*d ≤ 2^k)
    (many : S.card*(k+1) ≤ P.card) (degree : S.card*D ≤ C*(P.card*(4*d)))
    (pp : 0 < P.card) (pd : 0 < d)
    (v : Placed P S row l f G level w)
    (pos : ∀ x y, baseAdj G level x y → 0 < w x y)
    (sym : ∀ x y, w x y = w y x) (conn : ∀ x y, Reach (baseAdj G level) x y) :
    arcMass R G level (P.card*d^3) (4608*(16*(C+2)+2)^2) := by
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
    (fun z => ((f z,false),(f z,true)))
    (fun _ hx _ hy eq => v.inj hx hy (congrArg (fun u => u.1.1) eq))
    _ (fun _ _ => arc_iff.mpr (internal_adj G level _)) (fun e : (X × Bool) × (X × Bool) => (pairs (T e.1 e.2)).toFinset)
  intro i hi e he z hz
  obtain ⟨q,alongQ,unique,seen⟩ := v.slice h hi he
  simp only [ports,keep _ _ _ alongQ unique,List.mem_toFinset,forward_iff]
  exact seen z hz

end PathDiscrepancy.Window
