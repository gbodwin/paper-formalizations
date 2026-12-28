import RestorableShortestPaths.NameTransport
import RestorableShortestPaths.CoreTheorem8

/-! # Theorem 8 with arbitrary externally assigned node identifiers -/

namespace RestorableShortestPaths.Distributed.Preorder

open Local Discovery Truncated
variable {n D w : Nat} {G : Graph (Fin n)} {P : Neighbors n} {ids : Fin n → Nat}

def DenseResult (G : Graph (Fin n)) (P : Neighbors n) (S : Finset (Fin n)) (D c : Nat) :=
  ∃ o i, o.val = 0 ∧ Census G P o D i ∧
    ∃ m, ∃ edge : Fin m → Arc (Fin n), Presentation G (List.ofFn edge) ∧ One G P edge D c i ∧
      ((S=∅ ∧ Trivial G S ∧ ∀ z : Draws n m (c+5), Started P edge (2*2^i) S z) ∨
       (Two G P edge D c i S ∧ Three G P edge D c i S))

theorem theorem8_named (hp : Input G P) (hc : Connected G) (hd : Diameter G D)
    (hi : Function.Injective ids) (hw : ∀ v, ids v < 2^w) (hw' : 0 < w)
    (S : Finset (Fin n)) (c : Nat) :
    (n<2 ∧ Trivial G S) ∨
      ∃ i o, Elected G P ids D w i o ∧ expense i+postElection (2^i) ≤ 24*D+3 ∧
        ∃ e : Fin n ≃ Fin n,
          (∀ v, localNames P ids (flood P ids (2^i) v) (2^i) v =
            (n,(e v).val,(neighborImage P e (e v)).map Fin.val)) ∧
          DenseResult (rename G e) (neighborImage P e) (S.map e.toEmbedding) D c ∧
          (∀ (A : Finset (Arc (Fin n))) (f : Nat),
            Preserver (rename G e) (graphOf A) (S.map e.toEmbedding) (S.map e.toEmbedding) f →
            Preserver G (graphOf (oldEdges e A)) S S f ∧ (oldEdges e A).card = A.card) := by
  by_cases hn : n<2
  · exact Or.inl ⟨hn,tiny G S hn⟩
  obtain ⟨i,o,he,time,e,inp,conn,diam,names,_,_⟩ := normalize hp hc hd (by omega) hi hw hw'
  refine Or.inr ⟨i,o,he,time,e,names,?_,?_⟩
  · exact (Truncated.theorem8 inp conn diam _ c).resolve_left (fun h => hn h.1)
  · intro A f h
    exact ⟨original_edges e A ▸ original_preserver e _ _ _ h,oldEdges_card ..⟩

end RestorableShortestPaths.Distributed.Preorder

