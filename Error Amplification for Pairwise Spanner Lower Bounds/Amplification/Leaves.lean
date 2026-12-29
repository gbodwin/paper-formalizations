import Amplification.Detour
open SimpleGraph Finset
namespace Amplification.Leaves
open scoped Classical
noncomputable section
variable {V S : Type*} {G : SimpleGraph V} {f : S → V}
open Sum

def adj (G : SimpleGraph V) (f : S → V) : V ⊕ S → V ⊕ S → Prop
  | inl x, inl y => G.Adj x y
  | inl x, inr j => x = f j
  | inr i, inl y => y = f i
  | inr _, inr _ => False

def graph (G : SimpleGraph V) (f : S → V) : SimpleGraph (V ⊕ S) where
  Adj := adj G f
  symm := ⟨by rintro (x|x) (y|y) h; exact (show G.Adj x y from h).symm; exact h; exact h; exact h⟩
  loopless := ⟨by rintro (x|x) h; exact G.irrefl h; exact h⟩

def proj (f : S → V) := Sum.elim id f

lemma compress {a b : V ⊕ S} (w : (graph G f).Walk a b) :
    ∃ p : G.Walk (proj f a) (proj f b), p.length ≤ w.length ∧
      ∀ e ∈ p.edges, Sym2.map inl e ∈ w.edges := by
  induction w with
  | nil => exact ⟨.nil,le_rfl,by simp⟩
  | @cons x y z e p ih =>
    obtain ⟨q,hq,hs⟩ := ih
    have drop (he : proj f x = proj f y) :
        ∃ r : G.Walk (proj f x) (proj f z), r.length ≤ (Walk.cons e p).length ∧
          ∀ l ∈ r.edges, Sym2.map inl l ∈ (Walk.cons e p).edges := by
      rw [he]
      exact ⟨q,hq.trans (Nat.le_succ _),fun l hl => by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ (hs l hl)⟩
    cases x <;> cases y
    · rename_i u v
      have ee : G.Adj (proj f (inl u)) (proj f (inl v)) := e
      refine ⟨.cons ee q,by rw [Walk.length_cons,Walk.length_cons]; omega,?_⟩
      intro l hl
      rw [Walk.edges_cons] at hl
      rw [Walk.edges_cons]
      rcases List.mem_cons.mp hl with rfl|hl
      · exact List.mem_cons.mpr (.inl rfl)
      · exact List.mem_cons_of_mem _ (hs l hl)
    · exact drop e
    · exact drop (Eq.symm e)
    · contradiction

lemma peel {a : S} {b : V ⊕ S} (ne : inr a ≠ b)
    (w : (graph G f).Walk (inr a) b) :
    ∃ p : (graph G f).Walk (inl (f a)) b, p.length+1 = w.length ∧ p.edges ⊆ w.edges := by
  cases w with
  | nil => contradiction
  | @cons _ y _ e p =>
    cases y with
    | inr _ => contradiction
    | inl v =>
      change v = f a at e
      subst v
      exact ⟨p,rfl,fun _ h => List.mem_cons_of_mem _ h⟩

lemma extension {a b : S} (ne : a ≠ b) (w : (graph G f).Walk (inr a) (inr b)) :
    ∃ q : G.Walk (f a) (f b), q.length+2 ≤ w.length ∧
      ∀ e ∈ q.edges, Sym2.map inl e ∈ w.edges := by
  obtain ⟨p,hp,sp⟩ := peel (fun e => ne (Sum.inr.inj e)) w
  obtain ⟨r,hr,sr⟩ := peel (by simp) p.reverse
  obtain ⟨q,hq,sq⟩ := compress r.reverse
  simp only [proj, Sum.elim_inl, id_eq] at q hq sq
  rw [Walk.length_reverse] at hq hr
  refine ⟨q,by omega,?_⟩
  intro e he
  have h := sq e he
  rw [Walk.edges_reverse,List.mem_reverse] at h
  have hs := sr h
  rw [Walk.edges_reverse,List.mem_reverse] at hs
  exact sp hs

lemma grow {a b : S} (p : G.Walk (f a) (f b)) :
    ∃ w : (graph G f).Walk (inr a) (inr b), w.length = p.length+2 := by
  let i : G →g graph G f := ⟨inl, fun e => e⟩
  have l : (graph G f).Adj (inr a) (i (f a)) := rfl
  have r : (graph G f).Adj (i (f b)) (inr b) := rfl
  exact ⟨.cons l ((p.map i).append r.toWalk),by simp⟩

theorem required {a b : S} (ne : a ≠ b) {e : Sym2 V} (he : Requires G (f a) (f b) e) :
    Requires (graph G f) (inr a) (inr b) (Sym2.map inl e) ∧
    (graph G f).dist (inr a) (inr b) = G.dist (f a) (f b) + 2 := by
  obtain ⟨p,hp⟩ := he.1.exists_walk_length_eq_dist
  obtain ⟨w,hw⟩ := grow p
  have upper := dist_le w
  obtain ⟨u,hu⟩ := w.reachable.exists_walk_length_eq_dist
  obtain ⟨q,hq,_⟩ := extension ne u
  have h := dist_le q
  refine ⟨⟨w.reachable,?_⟩,by omega⟩
  intro v hv
  obtain ⟨r,hr,sr⟩ := extension ne v
  have := dist_le r
  exact sr _ (he.2 r (by omega))

theorem edge_bound [Fintype V] [Fintype S] (G : SimpleGraph V) (f : S → V) :
    (graph G f).edgeFinset.card ≤ G.edgeFinset.card + Fintype.card S := by
  let A := G.edgeFinset.image (Sym2.map (inl : V → V ⊕ S))
  let B := univ.image (fun s : S => s(inl (f s),inr s))
  have sub : (graph G f).edgeFinset ⊆ A ∪ B := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      have he : adj G f x y := mem_edgeFinset.mp h
      cases x <;> cases y <;> simp only [adj] at he
      · rename_i u v; exact mem_union_left _ (mem_image.mpr ⟨s(u,v),mem_edgeFinset.mpr he,rfl⟩)
      · subst_vars; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      · subst_vars; rw [Sym2.eq_swap]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le (card_image_le.trans card_univ.le)))
end
end Amplification.Leaves
