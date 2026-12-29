import PathDiscrepancy.Both
import PathDiscrepancy.Domain

/-! Explicit all-pairs tables on the connected support. Retain precisely
the same base edges during both perturbations. The edge restriction
uses only the internal edges of the ordered split. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V I : Type*} [DecidableEq V] [Fintype V]
variable {G : Finset (V × V)} {l : V → ℕ} {p : List V}

omit [Fintype V] [DecidableEq V] in
theorem chain_along (ha : p.IsChain (baseAdj G l))
    (inc : p.IsChain (fun u v => l u < l v)) : along G l p := by
  induction p using List.twoStepInduction with
  | nil => exact .nil
  | singleton => exact .singleton _
  | cons_cons x y t _ ih =>
    obtain ⟨xy,rest⟩ := List.isChain_cons_cons.mp ha
    obtain ⟨lt,tail⟩ := List.isChain_cons_cons.mp inc
    exact List.isChain_cons_cons.mpr
      ⟨xy.resolve_right (fun h => lt.asymm h.2),ih y rest tail⟩

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {P : Finset I} {n B : ℕ}

def BaseTable (R : Type*) [Field R] [LinearOrder R] (G : Finset (V × V)) (l : V → ℕ)
    (n B : ℕ) :=
  ∃ (d : V → V → R) (T : V → V → List V),
    (∀ x y, baseAdj G l x y → 0 < d x y) ∧ (∀ x y, d x y = d y x) ∧
    (∀ x y, uniqueSimple (baseAdj G l) d x y (T x y)) ∧
    lowerWitness (univ : Finset (V × V)) univ (fun e => (T e.1 e.2).toFinset) n B

def SplitTable (R : Type*) [Field R] [LinearOrder R] (G : Finset (V × V)) (l : V → ℕ)
    (n B : ℕ) :=
  ∃ (d : V × Bool → V × Bool → R) (T : V × Bool → V × Bool → List (V × Bool)),
    (∀ x y, graph G l x y → 0 < d x y) ∧ (∀ x y, d x y = d y x) ∧
    (∀ x y, uniqueSimple (graph G l) d x y (T x y)) ∧
    lowerWitness univ univ (vertexSet T) n B ∧
    lowerWitness univ (splitEdges univ G l) (edgeSet T) n B

theorem connected_tables {w : V → V → R}
    (pos : ∀ x y, baseAdj G l x y → 0 < w x y) (sym : ∀ x y, w x y = w y x)
    (conn : ∀ x y, Reach (baseAdj G l) x y) (p : I → List V)
    (designated : ∀ i ∈ P, along G l (p i) ∧
      ∃ s t, uniqueSimple (baseAdj G l) w s t (p i))
    (hard : lowerWitness P univ (fun i => (p i).toFinset) n B) :
    BaseTable R G l n B ∧ SplitTable R G l n B := by
  constructor
  · obtain ⟨d,hd,T,ht,keep⟩ := tie_break pos sym conn
    refine ⟨d,T,hd.pos,hd.sym,ht,hard.extend _ _ _ (Subset.refl _) ?_⟩
    intro i hi
    obtain ⟨_,s,t,h⟩ := designated _ hi
    exact ⟨(s,t),mem_univ _,by simp only [keep s t _ h]⟩
  obtain ⟨d,T,pd,sd,ht,keep⟩ := all_split pos sym conn
  have eq : ∀ i ∈ P, ∃ s t, T (s,false) (t,true) = lift (p i) := by
    intro i hi
    obtain ⟨inc,s,t,h⟩ := designated _ hi
    exact ⟨s,t,keep s t _ inc h⟩
  refine ⟨d,T,pd,sd,ht,(two_restrictions p hard T eq l).1,?_⟩
  apply (edge_witness p G l hard).extend _ _ _ (Subset.refl _)
  intro i hi
  obtain ⟨s,t,e⟩ := eq _ hi
  exact ⟨((s,false),(t,true)),mem_univ _,by simp only [edgeSet,e]⟩

end PathDiscrepancy.Ordered

namespace PathDiscrepancy.Domain
open Ordered Finset
variable {V I : Type*} [DecidableEq V] {K : Finset V}
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {P : Finset I} {n B : ℕ} {a : V → V → Prop} {w : V → V → R}

theorem tables (G : Finset (K × K)) (l : V → ℕ)
    (edge : ∀ u v : K, baseAdj G (fun x => l x) u v ↔ a u v)
    (ends : ∀ u v, a u v → v ∈ K)
    (pos : ∀ u v, a u v → 0 < w u v) (sym : ∀ u v, w u v = w v u)
    (conn : ∀ u ∈ K, ∀ v ∈ K, Reach a u v)
    (p : I → List V) (selected : ∀ i ∈ P, ∃ s t, uniqueSimple a w s t (p i) ∧
      (p i).toFinset ⊆ K ∧ (p i).IsChain (fun x y => l x < l y))
    (hard : lowerWitness P K (fun i => (p i).toFinset) n B) :
    BaseTable R G (fun x => l x) n B ∧ SplitTable R G (fun x => l x) n B := by
  classical
  have ex : ∀ i ∈ P, ∃ q : List K, q.map Subtype.val = p i := by
    intro i hi
    obtain ⟨_,_,_,sub,_⟩ := selected _ hi
    exact represent _ sub
  choose! q hq using ex
  refine connected_tables (w := fun x y : K => w x y)
    (fun x y h => pos _ _ ((edge _ _).mp h)) (fun _ _ => sym _ _)
    (fun x y => reaches x y edge ends (conn _ x.property _ y.property))
    q ?_ (restriction p q hq hard)
  intro i hi
  obtain ⟨_,_,h,_,inc⟩ := selected _ hi
  obtain ⟨s,t,g⟩ := included edge h (hq _ hi)
  rw [← hq i hi] at inc
  exact ⟨chain_along g.1.2.2 ((List.isChain_map (R := fun x y => l x < l y) Subtype.val).mp inc),s,t,g⟩

end PathDiscrepancy.Domain
