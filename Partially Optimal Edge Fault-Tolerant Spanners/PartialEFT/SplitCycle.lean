import PartialEFT.Full

namespace PartialEFT.Graph
variable {V W E : Type} {G : Graph V E} {J : Graph W E}
  {s t : W} {p : List E} {e : E}

/-- Changing only endpoints, with all old labels retained. -/
structure Projects (J : Graph W E) (G : Graph V E) (π : W → V) : Prop where
  left : ∀ d, π (J.left d) = G.left d
  right : ∀ d, π (J.right d) = G.right d

variable {π : W → V}

theorem Projects.link (h : J.Projects G π) (l : J.Link e s t) :
    G.Link e (π s) (π t) := by
  rw [Link, ← h.left e, ← h.right e]
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem Projects.walk (h : J.Projects G π) (w : J.Walk s t p) :
    G.Walk (π s) (π t) p := by
  induction w with
  | nil => exact .nil _
  | cons l _ ih => exact .cons (h.link l) ih

/-- A repeated undirected edge repeats at least one of its endpoints. -/
theorem Simple.trail (hs : J.Simple s t p) (w : J.Walk s t p) : p.Nodup := by
  induction w with
  | nil => exact List.nodup_nil
  | @cons s u t d p l w ih =>
    refine List.nodup_cons.mpr ⟨?_,ih ?_⟩
    · intro mem
      obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
      obtain ⟨x,y,i,j,z⟩ := w.pivot
      have matchEnds : (s = x ∧ u = y) ∨ (s = y ∧ u = x) := by
        rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      rcases matchEnds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact List.cons_ne_nil _ _ (hs [] (d :: a) (d :: b) s rfl (.nil _) (.cons l i) (.cons j z))
      · exact List.cons_ne_nil _ _ (hs [] (d :: (a ++ [d])) b s (by simp)
          (.nil _) (.cons l (i.append j.one)) z)
    · rintro a b c x eq i j z
      exact hs (d :: a) b c x (by simp [eq]) (.cons l i) j z

variable [LinearOrder E] {H : Finset E} {B : Finset (E × E)} {r : ℕ}

/-- Cut at the unique maximum e and orient the detour from s to t.
The projected closed trail need not itself be a simple cycle. -/
theorem Projects.subcycle (h : J.Projects G π) (l : J.Link e s t)
    (w : J.Walk s t p) (hs : J.Simple s t p) (len : p.length < r)
    (earlier : ∀ d ∈ p, d ∈ H ∧ d < e) :
    G.Walk (π t) (π t) (e :: p) ∧ (e :: p).Nodup ∧
    G.Link e (π s) (π t) ∧ ∃ q, q.Sublist p ∧ G.Walk (π s) (π t) q ∧
      G.Simple (π s) (π t) q ∧ q.length < r ∧ (∀ d ∈ q, d ∈ H ∧ d < e) := by
  have j := h.walk w
  obtain ⟨q,i,z,b⟩ := j.reduce
  exact ⟨.cons (h.link l).symm j,List.nodup_cons.mpr
    ⟨fun m => (earlier e m).2.false,hs.trail w⟩,h.link l,q,b,i,z,
    lt_of_le_of_lt b.length_le len,fun d hd => earlier d (b.subset hd)⟩

theorem Projects.strong (h : J.Projects G π) (a : G.Strong H B r) : J.Strong H B r := by
  refine ⟨a.1,?_⟩
  intro e he s t l p w z len early
  obtain ⟨_,_,i,q,b,v,y,j,c⟩ := h.subcycle l w z len early
  obtain ⟨d,m,block⟩ := a.2 e he _ _ i q v y j c
  exact ⟨d,b.subset m,block⟩

end PartialEFT.Graph
