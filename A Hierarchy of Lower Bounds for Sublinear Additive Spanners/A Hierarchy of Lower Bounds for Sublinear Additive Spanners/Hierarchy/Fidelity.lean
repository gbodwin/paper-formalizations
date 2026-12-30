import Hierarchy.Mixed
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Independent interface using mathlib's undirected graphs, distance,
reachability and finite sets of unordered edges. No custom walk or edge
representation occurs in the public statements below. -/
set_option autoImplicit false
namespace Hierarchy
open Filter
open scoped Classical
noncomputable section
variable {V : Type} {x y : V} {n : ℕ}

def Graph.simple (G : Graph V) : SimpleGraph V :=
  ⟨G.adj, ⟨fun _ _ => G.symm⟩, ⟨G.noLoop⟩⟩

theorem toMathlib {G : SimpleGraph V} (h : Walk G.Adj x y n) :
    ∃ w : G.Walk x y, w.length = n := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | step e => exact ⟨e.toWalk,rfl⟩
  | join _ _ ih jh =>
    obtain ⟨p,rfl⟩ := ih
    obtain ⟨q,rfl⟩ := jh
    exact ⟨p.append q, SimpleGraph.Walk.length_append _ _⟩

theorem fromMathlib {G : SimpleGraph V} (w : G.Walk x y) : Walk G.Adj x y w.length := by
  induction w with
  | nil => exact .nil _
  | cons e _ ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.add_comm]
    exact .join (.step e) ih

theorem shortest_iff {G : Graph V} :
    Shortest G x y n ↔ G.simple.Reachable x y ∧ G.simple.dist x y = n := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨w,rfl⟩ := toMathlib (G := G.simple) p
    have hr : G.simple.Reachable x y := ⟨w⟩
    obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
    exact ⟨hr, le_antisymm (SimpleGraph.dist_le w) (hq ▸ h _ (fromMathlib q))⟩
  · rintro ⟨hr,rfl⟩
    obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
    refine ⟨hp ▸ fromMathlib p, ?_⟩
    intro i hi
    obtain ⟨w,rfl⟩ := toMathlib (G := G.simple) hi
    exact SimpleGraph.dist_le w

theorem edge_rep [Fintype V] (H : SimpleGraph V) :
    ∃ E : Finset (V × V), E.card ≤ H.edgeFinset.card ∧ arc E = H.Adj := by
  choose g hg using (Sym2.mk_surjective (α := V))
  refine ⟨H.edgeFinset.image g, Finset.card_image_le, ?_⟩
  funext x y
  apply propext
  have h : ∀ a b, (a,b) ∈ H.edgeFinset.image g → H.Adj a b := by
    intro a b e
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp e
    have he' := hg z
    rw [he] at he'
    rw [← H.mem_edgeSet, show s(a,b) = z from he']
    exact SimpleGraph.mem_edgeFinset.mp hz
  constructor
  · rintro (e|e)
    · exact h x y e
    · exact (h y x e).symm
  · intro e
    have hz := Finset.mem_image_of_mem g (SimpleGraph.mem_edgeFinset.mpr (H.mem_edgeSet.mpr e))
    have eq : s((g s(x,y)).1,(g s(x,y)).2) = s(x,y) := hg _
    rcases Sym2.eq_iff.mp eq with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl ((show g s(x,y) = (x,y) from Prod.ext h1 h2) ▸ hz)
    · exact Or.inr ((show g s(x,y) = (y,x) from Prod.ext h1 h2) ▸ hz)

def Preserves (G H : SimpleGraph V) (f : ℕ → ℝ) :=
  H ≤ G ∧ ∀ x y, G.Reachable x y → H.Reachable x y ∧ (H.dist x y : ℝ) ≤ f (G.dist x y)

structure DistanceOracle (V : Type) (f : ℕ → ℝ) (s : ℕ) where
  encode : SimpleGraph V → (Fin s → Bool)
  answer : (Fin s → Bool) → V → V → Option ℝ
  lower : ∀ G x y a, answer (encode G) x y = some a →
    G.Reachable x y ∧ (G.dist x y : ℝ) ≤ a
  upper : ∀ G x y, G.Reachable x y → ∃ a, answer (encode G) x y = some a ∧ a ≤ f (G.dist x y)

def DistanceOracle.translate {f : ℕ → ℝ} {s : ℕ} (O : DistanceOracle V f s) :
    Oracle V f s where
  encode G := O.encode G.simple
  decode := O.answer
  sound G x y a e := by
    obtain ⟨hr,l⟩ := O.lower G.simple x y a e
    exact ⟨_, (shortest_iff.mpr ⟨hr,rfl⟩).1, l⟩
  stretch G x y d h := by
    obtain ⟨hr,rfl⟩ := shortest_iff.mp h
    exact O.upper _ _ _ hr

def PaperBound (n : ℕ) (f : ℕ → ℝ) (α : ℝ) :=
  (∃ G : SimpleGraph (Fin n), ∀ H, Preserves G H f →
    (n : ℝ)^α ≤ (H.edgeFinset.card : ℝ)) ∧
  ∀ s, DistanceOracle (Fin n) f s → (n : ℝ)^α ≤ (s : ℝ)

theorem Hard.paper {f : ℕ → ℝ} {α : ℝ} (h : Hard n f ((n : ℝ)^α)) : PaperBound n f α := by
  obtain ⟨⟨G,hg⟩,ho⟩ := h
  refine ⟨⟨G.simple, ?_⟩, fun _ O => ho _ O.translate⟩
  intro H he
  obtain ⟨E,hc,hE⟩ := edge_rep H
  apply le_trans _ (Nat.cast_le.mpr hc)
  apply hg E
  unfold Spanner
  rw [hE]
  refine ⟨fun _ _ e => he.1 e, ?_⟩
  intro x y d hxy
  obtain ⟨hr,rfl⟩ := shortest_iff.mp hxy
  obtain ⟨hw,hu⟩ := he.2 x y hr
  obtain ⟨p,hp⟩ := hw.exists_walk_length_eq_dist
  exact ⟨p.length, fromMathlib p, by rwa [hp]⟩
end
end Hierarchy
