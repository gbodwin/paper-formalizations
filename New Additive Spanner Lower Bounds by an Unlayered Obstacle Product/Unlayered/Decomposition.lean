import Unlayered.MoveTypes
namespace Unlayered.Product.Config
open Grid SimpleGraph Moves
open scoped Classical
noncomputable section
variable (C : Config) {u v : C.Node}

def Kind (u v : C.Node) (L : C.Record) :=
  C.Internal u v L ∨ C.Forward u v L ∨ C.Backward u v L ∨ C.Zigzag u v L

inductive Decomposed : {u v : C.Node} → C.product.Walk u v → List (List C.Node) → Prop
  | stop {s : C.Node} (h : C.Mark s) : Decomposed (.nil : C.product.Walk s s) []
  | step {s t z : C.Node} {p : C.product.Walk s z} {q : C.product.Walk z t} {L}
      (h : IsMove C.Mark p) (hk : C.Kind s z p.edges) (ht : Decomposed q L) :
      Decomposed (p.append q) (p.support.dropLast :: L)

theorem type_cut {p : C.product.Walk u v} {L} (hc : Cut C.Mark p L) (hp : p.IsPath) :
    C.Decomposed p L := by
  induction hc with
  | stop h => exact .stop h
  | step h _ ih => exact .step h (C.four _ h hp.of_append_left) (ih hp.of_append_right)

/-- Proposition 1 for the actual product, with the connector edges recorded. -/
theorem decomposition (a : C.Demand) (p : C.product.Walk (C.pair a).1 (C.pair a).2)
    (hp : p.IsPath) : ∃ L, C.Decomposed p L ∧ L.Pairwise List.Disjoint ∧
      (∀ l ∈ L, l.Nodup) ∧ p.support = L.flatten ++ [(C.pair a).2] := by
  obtain ⟨L,hc,h⟩ := Moves.decompose p (C.port_mark a 0) (C.port_mark a _) hp
  exact ⟨L,C.type_cut hc hp,h⟩

end
end Unlayered.Product.Config
