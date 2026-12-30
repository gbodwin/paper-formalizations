import Hierarchy.StrictBalls
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Finset
open scoped Classical
noncomputable section
namespace Zero31
variable {V : Type} [Fintype V] {G : Graph V} {A B : Finset V} {x y : V}

/-- Keep every incidence strictly farther from promotions than all sampled
neighbors. This part is empty if a farthest neighbor has been sampled. -/
def fringe (G : Graph V) (A B : Finset V) : Edges V :=
  univ.filter fun t => G.adj t.1 t.2 ∧ ∃ m, ¬ Access G B m t.2 ∧
    ∀ c ∈ A, G.adj t.1 c → Access G B m c

theorem absent (e : (x,y) ∈ fringe G A B) : y ∉ A := by
  obtain ⟨h,m,b,u⟩ := (mem_filter.mp e).2
  exact fun a => b (u y a h)

omit [Fintype V] in
theorem best (G : Graph V) (B C : Finset V) (x : V) :
    ∃ c : V, ∀ m, (∃ y ∈ C, ¬ Access G B m y) → c ∈ C ∧ ¬ Access G B m c := by
  induction C using Finset.induction_on with
  | empty => exact ⟨x,by simp⟩
  | @insert z C _ ih =>
    obtain ⟨c,hc⟩ := ih
    by_cases h : ∃ m, (∃ y ∈ C, ¬ Access G B m y) ∧ Access G B m z
    · obtain ⟨k,hk,hz⟩ := h
      obtain ⟨a,b⟩ := hc k hk
      refine ⟨c,?_⟩
      rintro m ⟨y,hy,d⟩
      refine ⟨mem_insert_of_mem a,?_⟩
      rcases mem_insert.mp hy with rfl|e
      · exact fun g => b (g.more (by by_contra! l;exact d (hz.more l.le)))
      exact (hc m ⟨y,e,d⟩).2
    refine ⟨z,?_⟩
    rintro m ⟨y,hy,d⟩
    refine ⟨mem_insert_self _ _,?_⟩
    rcases mem_insert.mp hy with rfl|e
    · exact d
    exact fun g => h ⟨m,⟨y,e,d⟩,g⟩

def Guard (G : Graph V) (A B : Finset V) (E : Edges V) :=
  ∀ x y, G.adj x y → ¬arc E x y → ∀ m, ¬Access G B m y →
    ∃ c ∈ A, (subgraph G E).adj x c ∧ ¬Access G B m c

theorem seed (G : Graph V) (A B : Finset V) :
    ∃ E : Edges V, E.card ≤ Fintype.card V + (fringe G A B).card ∧ Guard G A B E := by
  choose f hf using fun x => best G B (A.filter (G.adj x)) x
  let D := (univ : Finset V).image fun x => (x,f x)
  let E := D ∪ fringe G A B
  refine ⟨E,(card_union_le _ _).trans (Nat.add_le_add_right (card_image_le.trans card_univ.le) _),?_⟩
  intro x y a h m d
  have w : ∃ z ∈ A.filter (G.adj x), ¬ Access G B m z := by
    by_contra no
    apply h
    refine Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a,m,d,?_⟩))
    exact fun c hc e => Classical.byContradiction fun u => no ⟨c,mem_filter.mpr ⟨hc,e⟩,u⟩
  obtain ⟨u,v⟩ := hf x m w
  obtain ⟨b,t⟩ := mem_filter.mp u
  exact ⟨_,b,⟨t,Or.inl (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩))⟩,v⟩

omit [Fintype V] in
theorem Guard.more {E D : Edges V} (h : Guard G A B E) (e : E ⊆ D) : Guard G A B D := by
  intro x y a bad m d
  obtain ⟨z,hz,b,v⟩ := h x y a (fun b => bad (Upper.mono e x y ⟨a,b⟩).2) m d
  exact ⟨z,hz,Upper.mono e x z b,v⟩
end Zero31
end
