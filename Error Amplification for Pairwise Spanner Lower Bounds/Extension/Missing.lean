import Amplification
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace Extension
noncomputable section
variable {V : Type} {k : ℕ} {G : SimpleGraph V} {T : Finset V} {u v : Fin k → T}
  {J R B : Type}

def LayerEdge (i : Fin k) (e : Sym2 (Node T k)) : Prop :=
  ∀ a ∈ e, (lay T k).level a = i.val*k

lemma lifted_required (hk : 0 < k) (hr : ∀ i, G.Reachable (vec u i) (vec v i))
    (i : Fin k) {e : Sym2 V} (he : Requires G (vec u i) (vec v i) e) :
    Requires (graph G T k) (first hk u) (last hk v) (Sym2.map (lift u v i) e) := by
  obtain ⟨p,_⟩ := canonical hk u v hr
  refine ⟨p.reachable,?_⟩
  intro w hw
  by_contra bad
  let A := (graph G T k).deleteEdges {Sym2.map (lift u v i) e}
  have le : A ≤ graph G T k := deleteEdges_le _
  have sub : ∀ f ∈ w.edges, f ∈ A.edgeSet := by
    intro f hf
    unfold A
    rw [edgeSet_deleteEdges]
    exact ⟨w.edges_subset_edgeSet hf,fun h => bad
      ((show f = Sym2.map (lift u v i) e from h) ▸ hf)⟩
  have hw' : (lay T k).level (first hk u) + (w.transfer A sub).length ≤
      (lay T k).level (last hk v) + (lay T k).cost G (first hk u) (last hk v) := by
    rw [Walk.length_transfer,hw,exact_distance hk u v hr]
    exact (Nat.zero_add _).le
  obtain ⟨q,hq⟩ := Layout.tight (fun _ _ e => step (le e))
    (w.transfer A sub) hw' (copies hk u v) i
  have h : Sym2.map (lift u v i) e ∈ A.edgeSet := Layout.required_survives q hq he
  unfold A at h
  rw [edgeSet_deleteEdges] at h
  exact h.2 rfl

lemma layer_map (i : Fin k) (e : Sym2 V) :
    LayerEdge i (Sym2.map (lift u v i) e) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro a ha
    rw [Sym2.map_mk,Sym2.mem_iff] at ha
    rcases ha with rfl|rfl <;> rfl

/-- Lemma 2.4 for the repaired allocation, with sharp integral budget.
All witnesses belong to the genuine demand set, even with repeated tokens. -/
theorem missing [Fintype V] [Fintype J] [Fintype R] [Fintype B] [Nonempty B]
    (D : Blocks G T J R B) (hk : 0 < k) (H : SimpleGraph (Node T k))
    (few : H.edgeFinset.card < Fintype.card J * Fintype.card R^k * Fintype.card B) :
    ∃ p ∈ D.pairs hk, ∀ i : Fin k, ∃ e, LayerEdge i e ∧
      Requires (graph G T k) p.1 p.2 e ∧ e ∉ H.edgeSet := by
  by_contra! bad
  have good (q : Blocks.Token J R k) : ∃ i : Fin k, ∀ b, D.charge i q b ∈ H.edgeSet := by
    have hr (i : Fin k) : G.Reachable (vec (D.start q) i) (vec (D.finish q) i) :=
      (D.forced q.1 (q.2 i) (Classical.arbitrary B)).1
    obtain ⟨i,hi⟩ := bad (D.demand hk q) (mem_image_of_mem _ (mem_univ _))
    exact ⟨i,fun b => hi _ (layer_map i _) (lifted_required hk hr i (D.forced q.1 (q.2 i) b))⟩
  choose l hl using good
  let f (z : Blocks.Token J R k × B) := D.charge (l z.1) z.1 z.2
  have count : (univ : Finset (Blocks.Token J R k × B)).card ≤ H.edgeFinset.card :=
    card_le_card_of_injOn f (fun z _ => mem_edgeFinset.mpr (hl z.1 z.2))
      (D.no_collision l).injOn
  apply few.not_ge
  simpa only [card_univ,Blocks.Token,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using count
end
end Extension
