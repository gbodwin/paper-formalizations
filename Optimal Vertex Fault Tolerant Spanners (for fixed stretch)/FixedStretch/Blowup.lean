import FixedStretch.Upper
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace FixedStretch
open VFTSpanners SimpleGraph Finset
attribute [local instance] Classical.propDecidable

inductive Mode | vertex | edge

structure Fault (V : Type*) where
  nodes : Finset V
  links : Finset (Sym2 V)

variable {V : Type*} {t : ℕ}

def Legal (G : SimpleGraph V) (m : Mode) (f : ℕ) (D : Fault V) : Prop :=
  match m with
  | .vertex => D.nodes.card ≤ f ∧ D.links = ∅
  | .edge => D.nodes = ∅ ∧ D.links.card ≤ f ∧ ∀ e ∈ D.links, e ∈ G.edgeSet

/-- Every edge has a legal query for which it occurs on every short surviving walk. -/
def Critical [DecidableEq V] (G : SimpleGraph V) (m : Mode) (f s : ℕ) : Prop :=
  ∀ a b, G.Adj a b → ∃ D : Fault V, Legal G m f D ∧
    a ∉ D.nodes ∧ b ∉ D.nodes ∧ s(a,b) ∉ D.links ∧
    ∀ p : G.Walk a b, p.length ≤ s → Avoids D.nodes p →
      (∀ d ∈ p.edges, d ∉ D.links) → s(a,b) ∈ p.edges

abbrev blow (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) := G.comap Prod.fst

theorem edge_count [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    (blow G t).edgeFinset.card = G.edgeFinset.card * t^2 := by
  classical
  let e : (blow G t).Dart ≃ G.Dart × Fin t × Fin t :=
    { toFun := fun d => (⟨(d.fst.1,d.snd.1),d.adj⟩,d.fst.2,d.snd.2)
      invFun := fun d => ⟨((d.1.fst,d.2.1),(d.1.snd,d.2.2)),d.1.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [dart_card_eq_twice_card_edges,Fintype.card_prod,dart_card_eq_twice_card_edges,
    Fintype.card_prod,Fintype.card_fin,mul_assoc,← sq] at h
  omega

variable [DecidableEq V] {G : SimpleGraph V} {k f : ℕ}

private theorem projects (hg : HighGirth G (2*k)) {a b : V × Fin t}
    (hab : (blow G t).Adj a b) (p : (blow G t).Walk a b) (hl : p.length ≤ 2*k-1) :
    ∃ i j : Fin t, s((a.1,i),(b.1,j)) ∈ p.edges := by
  let π : blow G t →g G := ⟨Prod.fst,fun h => h⟩
  let q := p.map π
  have h : G.Adj (π a) (π b) := hab
  have hk : 0 < k := by
    by_contra! hn
    have hz : p.length = 0 := by omega
    exact hab.ne (Walk.eq_of_length_eq_zero hz)
  have he : q.bypass = h.toWalk :=
    hg.short_paths_unique q.bypass_isPath h.isPath_toWalk (by
      have hq := q.length_bypass_le_length
      have hlen : q.length = p.length := Walk.length_map _ _
      simp only [SimpleGraph.Adj.toWalk,Walk.length_cons,Walk.length_nil]
      omega)
  have hm : s(π a,π b) ∈ q.edges := q.edges_bypass_subset_edges (by simp [he])
  rw [show q = p.map π from rfl,Walk.edges_map] at hm
  obtain ⟨d,hd,heq⟩ := List.mem_map.mp hm
  induction d with | _ x y =>
    change s(x.1,y.1) = s(a.1,b.1) at heq
    rcases Sym2.eq_iff.mp heq with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact ⟨x.2,y.2,by rw [← hx,← hy]; exact hd⟩
    · exact ⟨y.2,x.2,by rw [← hx,← hy,Sym2.eq_swap]; exact hd⟩

private theorem ends {W : Type*} {H : SimpleGraph W} {a b x y : W} (p : H.Walk a b)
    (hd : s(x,y) ∈ p.edges) : x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil => simp at hd
  | @cons u v z h p ih =>
    simp only [Walk.edges_cons,List.mem_cons] at hd
    rcases hd with hxy|hd
    · rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [p.start_mem_support]
    · exact ⟨List.mem_cons_of_mem _ (ih hd).1,List.mem_cons_of_mem _ (ih hd).2⟩

private def others (a : V × Fin t) :=
  (univ.erase a.2).image (fun i => (a.1,i))

private theorem others_card (a : V × Fin t) : (others a).card ≤ t-1 := by
  apply card_image_le.trans
  simp [card_erase_of_mem]

private theorem in_others (a b : V × Fin t) :
    b ∈ others a ↔ b.1 = a.1 ∧ b.2 ≠ a.2 := by
  rcases b with ⟨v,j⟩
  simp [others,eq_comm,and_comm]

theorem vertex_critical (hg : HighGirth G (2*k)) (ht : 2*(t-1) ≤ f) :
    Critical (blow G t) .vertex f (2*k-1) := by
  intro a b hab
  have hn : a.1 ≠ b.1 := (show G.Adj a.1 b.1 from hab).ne
  refine ⟨⟨others a ∪ others b,∅⟩,⟨?_,rfl⟩,?_,?_,by simp,?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add (others_card a) (others_card b)).trans
      (by omega))
  · simp [in_others,hn]
  · simp [in_others,Ne.symm hn]
  intro p hl hp _
  obtain ⟨i,j,hd⟩ := projects hg hab p hl
  obtain ⟨hi,hj⟩ := ends p hd
  have hi' : i = a.2 := by
    by_contra h
    exact hp _ hi (mem_union_left _ ((in_others _ _).mpr ⟨rfl,h⟩))
  have hj' : j = b.2 := by
    by_contra h
    exact hp _ hj (mem_union_right _ ((in_others _ _).mpr ⟨rfl,h⟩))
  subst i j
  exact hd

private def bundle (a b : V × Fin t) :=
  (univ : Finset (Fin t × Fin t)).image (fun ij => s((a.1,ij.1),(b.1,ij.2)))

theorem edge_critical (hg : HighGirth G (2*k)) (ht : t*t ≤ f) :
    Critical (blow G t) .edge f (2*k-1) := by
  intro a b hab
  refine ⟨⟨∅,(bundle a b).erase s(a,b)⟩,⟨rfl,?_,?_⟩,by simp,by simp,by simp,?_⟩
  · exact card_erase_le.trans (card_image_le.trans (by simpa using ht))
  · intro e he
    obtain ⟨ij,_,rfl⟩ := mem_image.mp (mem_of_mem_erase he)
    exact (mem_edgeSet _).mpr hab
  intro p hl _ hp
  obtain ⟨i,j,hd⟩ := projects hg hab p hl
  by_contra h
  apply hp _ hd
  exact mem_erase.mpr ⟨fun he => h (he ▸ hd),mem_image_of_mem _ (mem_univ (i,j))⟩

/-- In three steps a traversal of the projected edge forces a traversal
at one of the ends. The middle step may traverse it backwards. -/
private theorem short_location {a b : V × Fin t} (p : (blow G t).Walk a b)
    (hl : p.length ≤ 3) {i j : Fin t} (h : s((a.1,i),(b.1,j)) ∈ p.edges) :
    (∃ j : Fin t, s(a,(b.1,j)) ∈ p.edges) ∨
    (∃ i : Fin t, s(b,(a.1,i)) ∈ p.edges) := by
  cases p with
  | nil => simp at h
  | @cons _ x _ ax q =>
    have hn : a.1 ≠ x.1 := (show G.Adj a.1 x.1 from ax).ne
    by_cases hx : x.1 = b.1
    · exact Or.inl ⟨x.2,by rw [← hx]; exact List.mem_cons_self⟩
    simp only [Walk.edges_cons,List.mem_cons,Sym2.eq_iff] at h
    have hq : s((a.1,i),(b.1,j)) ∈ q.edges := by grind
    cases q with
    | nil => simp at hq
    | @cons _ y _ xy r =>
      simp only [Walk.edges_cons,List.mem_cons,Sym2.eq_iff] at hq
      have hr : s((a.1,i),(b.1,j)) ∈ r.edges := by grind
      cases r with
      | nil => simp at hr
      | @cons _ z _ yz s =>
        simp only [Walk.length_cons] at hl
        have hz := Walk.eq_of_length_eq_zero (p := s) (by omega)
        subst z
        have hs : s.edges = [] := List.eq_nil_of_length_eq_zero (by rw [Walk.length_edges]; omega)
        have hy : y.1 ≠ b.1 := (show G.Adj y.1 b.1 from yz).ne
        simp only [Walk.edges_cons,hs,List.mem_singleton,Sym2.eq_iff] at hr
        have he : a.1 = y.1 := by grind
        exact Or.inr ⟨y.2,by rw [he,Sym2.eq_swap]; simp⟩

private def row (a b : V × Fin t) := (others b).image (fun x => s(a,x))

private theorem row_legal {a b : V × Fin t} (hab : (blow G t).Adj a b)
    {e : Sym2 (V × Fin t)} (he : e ∈ row a b) :
    e ∈ (blow G t).edgeSet ∧ e ≠ s(a,b) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨hf,hs⟩ := (in_others b x).mp hx
  refine ⟨(mem_edgeSet _).mpr ?_,?_⟩
  · change G.Adj a.1 x.1
    rw [hf]
    exact hab
  · intro he
    exact hs (congrArg Prod.snd (by rcases Sym2.eq_iff.mp he with h|h <;> grind : x = b))

theorem edge_three_critical (hg : HighGirth G (2*2)) (ht : 2*(t-1) ≤ f) :
    Critical (blow G t) .edge f 3 := by
  intro a b hab
  refine ⟨⟨∅,row a b ∪ row b a⟩,⟨rfl,?_,?_⟩,by simp,by simp,?_,?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add
      (card_image_le.trans (others_card b)) (card_image_le.trans (others_card a))).trans (by omega))
  · intro e he
    rcases mem_union.mp he with he|he
    · exact (row_legal hab he).1
    · exact (row_legal hab.symm he).1
  · intro he
    rcases mem_union.mp he with he|he
    · exact (row_legal hab he).2 rfl
    · exact (row_legal hab.symm he).2 Sym2.eq_swap
  intro p hl _ hp
  obtain ⟨i,j,h⟩ := projects hg hab p hl
  rcases short_location p hl h with ⟨j,hj⟩|⟨i,hi⟩
  · by_cases he : j = b.2
    · subst j; exact hj
    exact False.elim (hp _ hj (mem_union_left _ (mem_image_of_mem _
      ((in_others b (b.1,j)).mpr ⟨rfl,he⟩))))
  · by_cases he : i = a.2
    · subst i; rw [Sym2.eq_swap]; exact hi
    exact False.elim (hp _ hi (mem_union_right _ (mem_image_of_mem _
      ((in_others a (a.1,i)).mpr ⟨rfl,he⟩))))

end FixedStretch
