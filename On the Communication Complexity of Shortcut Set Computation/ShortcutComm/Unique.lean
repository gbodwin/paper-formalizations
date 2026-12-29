import ShortcutComm.Bridge

/-! Every subpath is unique in the union graph. Spanning a path edge
means the ordered interval between two path vertices contains that edge. -/

namespace ShortcutComm.Paths
variable {V : Type} [DecidableEq V] {x y z a b : V} {p : List V} {P : Family V}
  {F : Graph V} {k : ℕ}

theorem before_first (hy : y ∈ p) (w : Reach (graph P) x y) :
    ∃ z ∈ p, Reach (graph (P.erase p)) x z := by
  obtain ⟨k,t⟩ := w
  induction t with
  | nil => exact ⟨_,hy,.refl _⟩
  | @cons x u y _ e _ ih =>
    by_cases hx : x ∈ p
    · exact ⟨x,hx,.refl _⟩
    obtain ⟨z,hz,b⟩ := ih hy
    obtain ⟨q,hq,he⟩ := graph_iff.mp e
    have hn : q ≠ p := by intro h; subst q; exact hx (endpoints he).1
    exact ⟨z,hz,(Reach.edge (graph_iff.mpr
      ⟨q,Finset.mem_erase.mpr ⟨hn,hq⟩,he⟩)).trans b⟩

theorem System.between (h : System P) (hp : p ∈ P) (hx : x ∈ p) (hy : y ∈ p)
    (a : Reach (graph P) x z) (b : Reach (graph P) z y) : z ∈ p := by
  obtain ⟨v,hv,wv⟩ := before_first hy b
  have he : ∃ u ∈ p, Reach (graph (P.erase p)) u z := by
    obtain ⟨k,t⟩ := a
    rcases after_last p t with hw | ⟨u,hu,_,hw⟩
    · exact ⟨x,hx,hw⟩
    · exact ⟨u,hu,hw⟩
  obtain ⟨u,hu,wu⟩ := he
  have eq := h.noDetour p hp u hu v hv (wu.trans wv)
  subst v
  have sub := graph_mono (Finset.erase_subset p P)
  have e := h.dag.antisymm (wu.mono sub) (wv.mono sub)
  exact e ▸ hu

theorem System.adjacent (h : System P) (hp : p ∈ P) (hx : x ∈ p) (hy : y ∈ p)
    (e : graph P x y) : pathEdges p x y := by
  obtain ⟨q,hq,he⟩ := graph_iff.mp e
  by_cases eq : q = p
  · exact eq ▸ he
  have h' := h.noDetour p hp x hx y hy
    (.edge (graph_iff.mpr ⟨q,Finset.mem_erase.mpr ⟨eq,hq⟩,he⟩))
  exact False.elim (h.dag e (h' ▸ Reach.refl _))

theorem System.only_path (h : System P) (hp : p ∈ P) (hx : x ∈ p) (hy : y ∈ p)
    (w : Walk (graph P) x y k) : Walk (pathEdges p) x y k := by
  induction w with
  | nil => exact .nil _
  | cons e t ih =>
    have hz := h.between hp hx hy (.edge e) t.reach
    exact .cons (h.adjacent hp hx hz e) (ih hz hy)

structure Spans (P : Family V) (p : List V) (a b x y : V) : Prop where
  left : x ∈ p
  right : y ∈ p
  before : Reach (graph P) x a
  after : Reach (graph P) b y

theorem System.side (h : System P) (hp : p ∈ P) (e : pathEdges p a b) (hz : z ∈ p) :
    Reach (graph P) b z ∨ Reach (graph P) z a := by
  rcases compare hz (endpoints e).2 with ⟨_,w⟩ | w
  · cases w with
    | nil => exact .inl (.refl _)
    | cons f t =>
      obtain ⟨u,pre,last⟩ := (Walk.cons f t).last
      have he := reverse_functional (h.simple p hp) last e
      subst u
      exact .inr (pre.reach.mono (path_le hp))
  · exact .inl (w.mono (path_le hp))

theorem System.cross (h : System P) (hp : p ∈ P) (e : pathEdges p a b)
    (sub : F ≤ Reach (graph P)) (w : Walk F x y k) (hs : Spans P p a b x y) :
    ∃ u v, F u v ∧ Spans P p a b u v := by
  induction w with
  | nil => exact False.elim (h.dag (path_le hp _ _ e) (hs.after.trans hs.before))
  | @cons x z y _ f t ih =>
    have hz := h.between hp hs.left hs.right (sub x z f) (t.reach.lift sub)
    rcases h.side hp e hz with a' | b'
    · exact ⟨x,z,f,hs.left,hz,hs.before,a'⟩
    · exact ih ⟨hz,hs.right,b',hs.after⟩

theorem System.single (h : System P) (hp : p ∈ P) (e : pathEdges p a b)
    (f : graph P x y) (hs : Spans P p a b x y) : x = a ∧ y = b := by
  have he := h.adjacent hp hs.left hs.right f
  obtain ⟨_,w⟩ := along h.dag hp hs.left (endpoints e).1 hs.before
  cases w with
  | nil => exact ⟨rfl,functional (h.simple p hp) he e⟩
  | @cons _ z _ _ first tail =>
    have hz := functional (h.simple p hp) first he
    subst z
    exact False.elim (h.dag (path_le hp _ _ e)
      (hs.after.trans (tail.reach.mono (path_le hp))))

/-- Theorem 25, item 1. A positive answer certifies every spanned edge
in the private-input union. -/
theorem System.forced (h : System P) (hp : p ∈ P) (e : pathEdges p a b)
    (sub : F ≤ graph P) (w : Reach F x y) (hs : Spans P p a b x y) : F a b := by
  obtain ⟨_,t⟩ := w
  obtain ⟨u,v,f,hf⟩ := h.cross hp e (fun i j g => Reach.edge (sub i j g)) t hs
  obtain ⟨rfl,rfl⟩ := h.single hp e (sub _ _ f) hf
  exact f

end ShortcutComm.Paths
