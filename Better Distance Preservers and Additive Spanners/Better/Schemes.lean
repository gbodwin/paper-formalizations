import Better.Upper

namespace Better
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Select a shortest route for every ordered pair, including diagonal
pairs. We use connected graphs in the lower bound. -/
abbrev Scheme (G : SimpleGraph V) := (p : V × V) → Route (arcs G) (arcs G) p

/-- All strict interior vertices of every subpath are determined by its
ordered endpoints and the index from the first one, in either direction. -/
def Canonical {K : Arcs V} {x y : V} {n : ℕ} (rule : V → V → ℕ → V)
    (w : Walk K x y n) :=
  ∀ i k j, i < k → k < j → j ≤ n →
    w.atV k = rule (w.atV i) (w.atV j) (k-i) ∧
    w.atV k = rule (w.atV j) (w.atV i) (j-k)

omit [Fintype V] in
theorem Canonical.reverse {K : Arcs V} {x y : V} {n : ℕ} {rule : V → V → ℕ → V}
    {w : Walk K x y n} (h : Canonical rule w) (hs : Symm K) :
    Canonical rule (w.rev hs) := by
  intro i k j a b c
  have v := h (n-j) (n-k) (n-i) (by omega) (by omega) (by omega)
  rw [show n-k-(n-j)=j-k by omega,show n-i-(n-k)=k-i by omega] at v
  exact v.symm

/-- The intersection is a continuous subpath of both routes. In index
form, between any two common vertices every intermediate vertex agrees
in order, with a possible reversal. -/
def Consistent (π : Scheme G) :=
  ∀ p q i j a b, i < j → j ≤ (π p).n → a ≤ (π q).n → b ≤ (π q).n →
    (π p).w.atV i = (π q).w.atV a → (π p).w.atV j = (π q).w.atV b →
    (a < b ∧ b-a = j-i ∧ ∀ k, i < k → k < j →
      (π p).w.atV k = (π q).w.atV (a+(k-i))) ∨
    (b < a ∧ a-b = j-i ∧ ∀ k, i < k → k < j →
      (π p).w.atV k = (π q).w.atV (a-(k-i)))

theorem consistent_of_rule (π : Scheme G) (rule : V → V → ℕ → V)
    (h : ∀ p, Canonical rule (π p).w) : Consistent π := by
  intro p q i j a b ij hj ha hb ea eb
  have sy : Symm (arcs G) := fun _ _ e => mem_arcs.mpr (mem_arcs.mp e).symm
  have u := (π p).w.portion i j ij.le hj
  rw [ea,eb] at u
  rcases le_total a b with ab|ab
  · have v := (π q).w.portion a b ab hb
    rw [← ea,← eb] at v
    have x := (π p).w.gap (Finset.Subset.refl _) (π p).sh (ij.le.trans hj) hj v
    have y := (π q).w.gap (Finset.Subset.refl _) (π q).sh ha hb u
    left
    refine ⟨by omega,by omega,?_⟩
    intro k ki kj
    rw [(h p i k j ki kj hj).1,ea,eb,
      (h q a (a+(k-i)) b (by omega) (by omega) hb).1,Nat.add_sub_cancel_left]
  · have v := (π q).w.portion b a ab ha
    rw [← ea,← eb] at v
    have x := (π p).w.gap (Finset.Subset.refl _) (π p).sh (ij.le.trans hj) hj (v.rev sy)
    have y := (π q).w.gap (Finset.Subset.refl _) (π q).sh hb ha (u.rev sy)
    right
    refine ⟨by omega,by omega,?_⟩
    intro k ki kj
    rw [(h p i k j ki kj hj).1,ea,eb,
      (h q b (a-(k-i)) a (by omega) (by omega) ha).2,
      show a-(a-(k-i)) = k-i by omega]

def overlay (π : Scheme G) (P : Finset (V × V)) : Set (Sym2 V) :=
  {e | ∃ p ∈ P, ∃ i < (π p).n, e = s((π p).w.atV i,(π p).w.atV (i+1))}

theorem overlay_preserves (π : Scheme G) (P : Finset (V × V)) :
    ∃ H : SimpleGraph V, H.edgeSet = overlay π P ∧ H ≤ G ∧
      ∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2 := by
  have sub : overlay π P ⊆ G.edgeSet := by
    rintro _ ⟨p,_,i,hi,rfl⟩
    exact mem_arcs.mp ((π p).w.step i hi)
  let H : SimpleGraph V := {
    Adj := fun x y => s(x,y) ∈ overlay π P
    symm := ⟨fun x y h => by rwa [Sym2.eq_swap]⟩
    loopless := ⟨fun _ h => ((G.mem_edgeSet).mp (sub h)).ne rfl⟩ }
  have le : H ≤ G := fun _ _ h => sub h
  refine ⟨H,?_,le,?_⟩
  · ext e
    induction e using Sym2.inductionOn with
    | _ x y => rfl
  intro p hp
  refine le_antisymm ?_ (SimpleGraph.edist_anti le)
  let w := (π p).w
  let v : Walk (arcs H) p.1 p.2 (π p).n :=
    ⟨w.atV,w.first,w.last,fun i hi => mem_arcs.mpr (show H.Adj _ _ from ⟨p,hp,i,hi,rfl⟩)⟩
  apply le_trans (walk_bound (H := H) (fun _ _ h => mem_arcs.mp h) v)
  by_cases hr : G.Reachable p.1 p.2
  · obtain ⟨t,ht⟩ := hr.exists_walk_length_eq_edist
    rw [← ht]
    exact ENat.natCast_le_natCast.mpr ((π p).sh (m := t.length)
      ⟨t.getVert,t.getVert_zero,t.getVert_length,fun _ h => mem_arcs.mpr (t.adj_getVert_succ h)⟩)
  · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
    exact le_top
end Better
