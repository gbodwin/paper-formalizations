import ShortcutComm.Initial

/-! Appendix A. Simple paths as lists, their ordered pairs, and the
directed union graph of a finite path system. -/

namespace ShortcutComm.Paths
open Initial

abbrev Family (V : Type) := Finset (List V)

variable {V : Type} {p q : List V} {x y z : V} {G : Graph V} {k : ℕ}

theorem endpoints (e : pathEdges p x y) : x ∈ p ∧ y ∈ p := by
  obtain ⟨a,b,h⟩ := e
  simp [h]

theorem tail_edge (e : pathEdges (x :: p) y z) :
    (x = y ∧ ∃ q, p = z :: q) ∨ pathEdges p y z := by
  obtain ⟨a,b,h⟩ := e
  cases a with
  | nil => exact .inl ⟨(List.cons.inj h).1,b,(List.cons.inj h).2⟩
  | cons u a => exact .inr ⟨_,_,(List.cons.inj h).2⟩

theorem functional (h : p.Nodup) (a : pathEdges p x y) (b : pathEdges p x z) :
    y = z := by
  induction p with
  | nil => exact False.elim (List.not_mem_nil (endpoints a).1)
  | cons u p ih =>
    obtain ⟨hn,hp⟩ := List.nodup_cons.mp h
    rcases tail_edge a with ⟨rfl,ua,ha⟩ | a
    · rcases tail_edge b with ⟨_,ub,hb⟩ | b
      · exact (List.cons.inj (ha.symm.trans hb)).1
      · exact False.elim (hn (endpoints b).1)
    · rcases tail_edge b with ⟨rfl,_⟩ | b
      · exact False.elim (hn (endpoints a).1)
      · exact ih hp a b

theorem reverse_functional (h : p.Nodup) (a : pathEdges p x z) (b : pathEdges p y z) :
    x = y := by
  rw [← pathEdges_rev] at a b
  exact functional (List.nodup_reverse.mpr h) a b

theorem compare (hx : x ∈ p) (hy : y ∈ p) :
    Reach (pathEdges p) x y ∨ Reach (pathEdges p) y x := by
  induction p with
  | nil => simp at hx
  | cons a p ih =>
    rcases List.mem_cons.mp hx with rfl | hmx
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl (.refl _)
      · exact .inl (pathEdges_reach _ hy)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inr (pathEdges_reach _ hmx)
      · exact Or.imp (fun w => w.mono (pathEdges_cons a p))
          (fun w => w.mono (pathEdges_cons a p)) (ih hmx hy)

theorem last_vertex (h : p ≠ []) :
    ∃ y ∈ p, ∀ x ∈ p, Reach (pathEdges p) x y := by
  obtain ⟨a,b,hb⟩ := List.exists_cons_of_ne_nil
    (show p.reverse ≠ [] by simpa using h)
  refine ⟨a,List.mem_reverse.mp (by rw [hb]; exact List.mem_cons_self),?_⟩
  intro x hx
  have hm := List.mem_reverse.mpr hx
  rw [hb] at hm
  rw [← pathEdges_rev,hb]
  rcases List.mem_cons.mp hm with rfl | hm
  · exact .refl _
  · exact (pathEdges_reach _ hm).reverse

theorem ends (h : p ≠ []) :
    ∃ x ∈ p, ∃ y ∈ p, ∀ z ∈ p, Reach (pathEdges p) x z ∧ Reach (pathEdges p) z y := by
  obtain ⟨y,hy,hs⟩ := last_vertex h
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil h
  refine ⟨x,List.mem_cons_self,y,hy,fun z hz => ⟨?_,hs z hz⟩⟩
  rcases List.mem_cons.mp hz with rfl | hm
  · exact .refl _
  · exact pathEdges_reach _ hm

variable [DecidableEq V] {P Q : Family V}

def edges (P : Family V) : Edges V := P.biUnion links

def graph (P : Family V) := rel (edges P)

theorem mem_edges : (x,y) ∈ edges P ↔ ∃ p ∈ P, pathEdges p x y := by
  rw [edges,Finset.mem_biUnion]
  simp only [← links_eq,rel]

theorem graph_iff : graph P x y ↔ ∃ p ∈ P, pathEdges p x y := mem_edges

theorem graph_mono (h : P ⊆ Q) : graph P ≤ graph Q := by
  intro a b e
  obtain ⟨p,hp,e⟩ := graph_iff.mp e
  exact graph_iff.mpr ⟨p,h hp,e⟩

theorem path_le (h : p ∈ P) : pathEdges p ≤ graph P :=
  fun _ _ e => graph_iff.mpr ⟨p,h,e⟩

theorem along (hg : DAG (graph P)) (hp : p ∈ P) (hx : x ∈ p) (hy : y ∈ p)
    (w : Reach (graph P) x y) : Reach (pathEdges p) x y := by
  rcases compare hx hy with h | h
  · exact h
  · have e := hg.antisymm w (h.mono (path_le hp))
    subst y
    exact .refl _

theorem links_count (hp : p.Nodup) : (links p).card = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      obtain ⟨hn,hp⟩ := List.nodup_cons.mp hp
      have he : (a,b) ∉ links (b :: p) := by
        intro ha
        have h : rel (links (b :: p)) a b := ha
        rw [links_eq] at h
        exact hn (endpoints h).1
      rw [links,Finset.card_insert_of_notMem he,ih hp]
      simp

end ShortcutComm.Paths
