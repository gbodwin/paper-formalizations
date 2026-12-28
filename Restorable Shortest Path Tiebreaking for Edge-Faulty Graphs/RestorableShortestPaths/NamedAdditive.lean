import RestorableShortestPaths.NamedApplications
import RestorableShortestPaths.CoreTheorem9

/-! # Distributed additive spanners with externally assigned identifiers -/

namespace RestorableShortestPaths.Distributed.Preorder

open Local Discovery Truncated _root_.RestorableShortestPaths.Distributed.Additive
variable {n D w : Nat} {G : Graph (Fin n)} {P : Neighbors n} {ids : Fin n → Nat}

def DenseAdditive (G : Graph (Fin n)) (P : Neighbors n) (D c : Nat) :=
  ∃ o i, o.val = 0 ∧ Census G P o D i ∧
    ∃ m, ∃ edge : Fin m → Arc (Fin n), Presentation G (List.ofFn edge) ∧
      First G P edge D c i ∧ Second G P edge D c i ∧ Third G P edge D c i

/-- Normalize the identifiers using physical neighbor communications. Each
spanner constructed under the computed names transfers to the actual
graph, preserving its size, fault budget and additive error. -/
theorem corollary9_named (hp : Input G P) (hc : Connected G) (hd : Diameter G D)
    (hi : Function.Injective ids) (hw : ∀ v, ids v < 2^w) (hw' : 0 < w)
    (c : Nat) :
    (n<2 ∧ (∀ f, Spanner G (graphOf ∅) f 4) ∧
      (edges (graphOf (∅ : Finset (Arc (Fin n))))).card = 0) ∨
      ∃ i o, Elected G P ids D w i o ∧ expense i+postElection (2^i) ≤ 24*D+3 ∧
        ∃ e : Fin n ≃ Fin n,
          (∀ v, localNames P ids (flood P ids (2^i) v) (2^i) v =
            (n,(e v).val,(neighborImage P e (e v)).map Fin.val)) ∧
          DenseAdditive (rename G e) (neighborImage P e) D c ∧
          (∀ (A : Finset (Arc (Fin n))) (f k : Nat),
            Spanner (rename G e) (graphOf A) f k →
            Spanner G (graphOf (oldEdges e A)) f k ∧ (oldEdges e A).card = A.card) := by
  by_cases hn : n<2
  · exact Or.inl ⟨hn,fun f => (tiny_spanner G hn f).1,(tiny_spanner G hn 1).2⟩
  obtain ⟨i,o,he,time,e,inp,conn,diam,names,_,_⟩ := normalize hp hc hd (by omega) hi hw hw'
  refine Or.inr ⟨i,o,he,time,e,names,?_,?_⟩
  · exact (Additive.corollary9 inp conn diam c).resolve_left (fun h => hn h.1)
  · intro A f k h
    exact ⟨original_edges e A ▸ original_spanner e _ h,oldEdges_card ..⟩

end RestorableShortestPaths.Distributed.Preorder
