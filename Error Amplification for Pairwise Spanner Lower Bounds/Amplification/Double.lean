import Amplification.Detour
open SimpleGraph Finset
namespace Amplification.Double
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {u v : V}

def graph (G : SimpleGraph V) : SimpleGraph (V × Fin 2) where
  Adj x y := G.Adj x.1 y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem colored (G : SimpleGraph V) : TwoColor (graph G) := ⟨Prod.snd,fun _ _ h => h.2⟩

def tag (G : SimpleGraph V) (v u : V) : V × Fin 2 := (u,⟨G.dist u v % 2,by omega⟩)
def forget (G : SimpleGraph V) : graph G →g G := ⟨Prod.fst,fun h => h.1⟩

lemma lift (hr : G.Reachable u v) :
    ∃ p : (graph G).Walk (tag G v u) (v,0), p.length = G.dist u v := by
  induction h : G.dist u v using Nat.strong_induction_on generalizing u with
  | h n ih =>
    by_cases he : u = v
    · subst u
      rw [← h]
      simp [tag]
    obtain ⟨x,e,hx⟩ := descent hr he
    obtain ⟨p,hp⟩ := ih (G.dist x v) (by omega) (e.symm.reachable.trans hr) rfl
    have e' : (graph G).Adj (tag G v u) (tag G v x) := by
      refine ⟨e,?_⟩
      intro eq
      have heq : G.dist u v % 2 = G.dist x v % 2 := congrArg Fin.val eq
      omega
    exact ⟨p.cons e',by rw [Walk.length_cons]; omega⟩

lemma trace {a b : V × Fin 2} (p : (graph G).Walk a b)
    (hb : b.2 = 0) (hp : p.length = G.dist a.1 b.1) :
    a = tag G b.1 a.1 ∧ ∀ e ∈ (p.map (forget G)).edges, Sym2.map (tag G b.1) e ∈ p.edges := by
  induction p with
  | nil =>
    exact ⟨Prod.ext rfl (by simp [tag,hb]),by simp⟩
  | @cons a c b h p ih =>
    have edge : G.Adj a.1 c.1 := h.1
    have hl := edge.reachable.dist_triangle_left b.1
    rw [dist_eq_one_iff_adj.mpr edge] at hl
    have hl' : G.dist c.1 b.1 ≤ p.length :=
      (dist_le (p.map (forget G))).trans_eq (Walk.length_map ..)
    rw [Walk.length_cons] at hp
    obtain ⟨hc,hc'⟩ := ih hb (by omega)
    have ha : a = tag G b.1 a.1 := by
      refine Prod.ext rfl (Fin.ext ?_)
      have hn : a.2 ≠ c.2 := h.2
      have hm : c.2.val = G.dist c.1 b.1 % 2 := congrArg (fun s => s.2.val) hc
      change a.2.val = G.dist a.1 b.1 % 2
      omega
    refine ⟨ha,?_⟩
    intro e he
    rw [Walk.edges_cons]
    rw [Walk.edges_map,Walk.edges_cons,List.map_cons] at he
    rcases List.mem_cons.mp he with rfl|he
    · exact List.mem_cons.mpr (.inl (congrArg₂ Sym2.mk ha.symm hc.symm))
    · exact List.mem_cons_of_mem _ (hc' _ (by rw [Walk.edges_map]; exact he))

theorem required {e : Sym2 V} (h : Requires G u v e) :
    Requires (graph G) (tag G v u) (v,0) (Sym2.map (tag G v) e) ∧
    (graph G).dist (tag G v u) (v,0) = G.dist u v := by
  obtain ⟨p,hp⟩ := lift h.1
  have hu := (dist_le p).trans_eq hp
  have lo (q : (graph G).Walk (tag G v u) (v,0)) : G.dist u v ≤ q.length :=
    (dist_le (q.map (forget G))).trans_eq (Walk.length_map ..)
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  have eq := le_antisymm hu ((lo q).trans_eq hq)
  refine ⟨⟨p.reachable,?_⟩,eq⟩
  intro w hw
  exact (trace w rfl (hw.trans eq)).2 e (h.2 (w.map (forget G)) ((Walk.length_map ..).trans (hw.trans eq)))

lemma recover (G : SimpleGraph V) (v : V) (e : Sym2 V) :
    Sym2.map Prod.fst (Sym2.map (tag G v) e) = e := by
  rw [Sym2.map_map]
  exact congrFun Sym2.map_id e

theorem edge_bound [Fintype V] (G : SimpleGraph V) :
    (graph G).edgeFinset.card ≤ G.edgeFinset.card * 4 := by
  let f (e : Sym2 V) := (univ : Finset (Fin 2 × Fin 2)).image
    (fun c => s((e.out.1,c.1),(e.out.2,c.2)))
  have sub : (graph G).edgeFinset ⊆ G.edgeFinset.biUnion f := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      have hadj : (graph G).Adj a b := mem_edgeFinset.mp he
      let l := s(a.1,b.1)
      refine mem_biUnion.mpr ⟨l,mem_edgeFinset.mpr hadj.1,?_⟩
      have h : s(l.out.1,l.out.2) = s(a.1,b.1) := Quot.out_eq l
      rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact mem_image.mpr ⟨(a.2,b.2),mem_univ _,by simp only [h₁,h₂]⟩
      · exact mem_image.mpr ⟨(b.2,a.2),mem_univ _,by simp only [h₁,h₂]; exact Sym2.eq_swap⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ f 4 fun _ _ =>
    card_image_le.trans (by simp))
end
end Amplification.Double
