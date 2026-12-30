import Hierarchy.Buying
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {E D : Edges V}
variable {A B : Set V} {x y z : V} {n γ i : ℕ}

omit [Fintype V] in
theorem next_step (G : Graph V) (A : Set V) (x : V) :
    ∃ y, ∀ m, x ∉ A → Access G A m x → G.adj x y ∧ 0 < m ∧ Access G A (m-1) y := by
  by_cases h : x ∉ A ∧ ∃ m, Access G A m x
  · let n := Nat.find h.2
    obtain ⟨v,hv,k,p,hk⟩ := Nat.find_spec h.2
    obtain ⟨f,e,g,w⟩ := line p
    have h0 : 0 < k := by
      by_contra! he
      have hx : x = v := by rw [← e,← g,show k=0 by omega]
      exact h.1 (hx.symm ▸ hv)
    refine ⟨f 1,?_⟩
    intro m _ hm
    have hkn := hk.trans (Nat.find_min' h.2 hm)
    have w' := w 0 h0
    rw [e] at w'
    exact ⟨w',by omega,v,hv,_,g ▸ piece f w h0 le_rfl,by omega⟩
  · exact ⟨x, fun m hx ht => (h ⟨hx,m,ht⟩).elim⟩

theorem forest (G : Graph V) (A : Set V) :
    ∃ E : Edges V, E.card ≤ Fintype.card V ∧ Forest G (subgraph G E) A := by
  choose p hp using next_step G A
  let E := Finset.univ.image fun x => (x,p x)
  refine ⟨E,Finset.card_image_le.trans Finset.card_univ.le,?_⟩
  have aux (n : ℕ) (x : V) (hx : Access G A n x) : Access (subgraph G E) A n x := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases h : x ∈ A
      · exact ⟨x,h,(Near.refl _ _).weaken (by omega)⟩
      obtain ⟨adj,hn,g⟩ := hp x n h hx
      obtain ⟨v,hv,w⟩ := ih (n-1) (by omega) _ g
      have e : (subgraph G E).adj x (p x) :=
        ⟨adj,Or.inl (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)⟩
      exact ⟨v,hv,((AdjNear e).trans w).weaken (by omega)⟩
  exact fun x v n hv h => aux n x ⟨v,hv,h⟩

omit [Fintype V] in
theorem Forest.enlarge (h : Forest G (subgraph G E) A) (i : E ⊆ D) :
    Forest G (subgraph G D) A := by
  intro x v m hv hm
  obtain ⟨u,hu,p⟩ := h _ _ _ hv hm
  exact ⟨u,hu,p.lift (mono i)⟩

omit [Fintype V] in
theorem Join.enlarge {L e b : ℕ} (h : Join G (subgraph G E) A B L e b) (i : E ⊆ D) :
    Join G (subgraph G D) A B L e b := by
  intro x hx y hy m hm g
  exact (h x hx y hy m hm g).imp_left fun u => u.lift (mono i)

theorem first (G : Graph V) (A : Set V) :
    ∃ E : Edges V, E.card ≤ Fintype.card V + (pairs G Set.univ A).card ∧
      Local G (subgraph G E) A 1 0 1 := by
  obtain ⟨D,hD,g⟩ := forest G A
  let E := D ∪ pairs G Set.univ A
  have f : Forest G (subgraph G E) A := g.enlarge Finset.subset_union_left
  refine ⟨E,(Finset.card_union_le _ _).trans (Nat.add_le_add_right hD _),?_⟩
  have access (x y : V) (adj : G.adj x y) (e : ¬(subgraph G E).adj x y) :
      Access (subgraph G E) A 1 x := by
    by_cases h : Access G A 1 x
    · obtain ⟨v,hv,p⟩ := h
      exact f x v _ hv p
    have mem (U : Set V) (hx : x ∈ U) (hy : y ∈ U) : (x,y) ∈ pairs G U A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hy,1,AdjNear adj,h⟩
    exact (e ⟨adj,Or.inl (Finset.mem_union_right _ (mem Set.univ trivial trivial))⟩).elim
  intro x y n p l
  obtain ⟨u,rfl,rfl,w⟩ := line p
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n; exact Or.inl (.refl _ _)
  · have : n = 1 := by omega
    subst n
    have a := w 0 (by decide)
    by_cases e : (subgraph G E).adj (u 0) (u 1)
    · exact Or.inl (AdjNear e)
    exact Or.inr ⟨access _ _ a e,access _ _ (G.symm a) (fun b => e ((subgraph G E).symm b))⟩

theorem join_exact (G : Graph V) (A B : Set V) (L : ℕ) :
    ∃ E : Edges V, E.card ≤ (pairs G A B).card*L ∧ Join G (subgraph G E) A B L 0 0 := by
  have choosePath (p : V × V) : ∃ E : Edges V, E.card ≤ L ∧
      ∀ n ≤ L, Near G p.1 p.2 n → Near (subgraph G E) p.1 p.2 n := by
    by_cases h : Near G p.1 p.2 L
    · obtain ⟨m,hm,w⟩ := h.min
      obtain ⟨E,e,g⟩ := path_set w.1
      exact ⟨E,e.trans hm,fun n _ hn => g.weaken (shortest_le w hn)⟩
    exact ⟨∅,by simp,fun _ l w => (h (w.weaken l)).elim⟩
  choose path cost fits using choosePath
  let E := (pairs G A B).biUnion path
  refine ⟨E,by apply Finset.card_biUnion_le_card_mul; exact fun p _ => cost p,?_⟩
  have aux (u v : V) (hu : u ∈ A) (hv : v ∈ A) (m : ℕ) (hm : m ≤ L) (h : Near G u v m)
      (bad : ¬Near (subgraph G E) u v m) : Access G B m u := by
    by_contra hx
    have hp : (u,v) ∈ pairs G A B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hv,m,h,hx⟩
    exact bad ((fits (u,v) m hm h).lift (mono (Finset.subset_biUnion_of_mem path hp)))
  intro u hu v hv m hm h
  by_cases e : Near (subgraph G E) u v m
  · exact Or.inl e
  exact Or.inr ⟨aux u v hu hv m hm h e,aux v u hv hu m hm h.flip (fun p => e p.flip)⟩

end
end Hierarchy.Upper
