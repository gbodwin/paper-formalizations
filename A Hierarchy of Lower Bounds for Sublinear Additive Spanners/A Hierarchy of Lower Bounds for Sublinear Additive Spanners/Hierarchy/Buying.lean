import Hierarchy.Charge
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {E D : Edges V}
variable {A B : Set V} {x y z : V} {n γ i : ℕ}

theorem augment (base : Local G (subgraph G E) A 1 0 γ)
    (hx : x ∈ A) (hy : y ∈ A) (w : Shortest G x y n)
    (far : ¬Access G B (n+2*γ) x) (bad : ¬Near (subgraph G E) x y (n+2*γ)) :
    ∃ D : Edges V, E ⊆ D ∧ E.card < D.card ∧
      D.card + (score G A B γ E).card ≤ E.card + (score G A B γ D).card := by
  obtain ⟨f,rfl,rfl,line⟩ := line w.1
  let missing := (Finset.range n).filter fun i => ¬arc E (f i) (f (i+1))
  let D := E ∪ missing.image (fun i => (f i,f (i+1)))
  have hd : E ⊆ D := Finset.subset_union_left
  have p : ∀ i, i < n → (subgraph G D).adj (f i) (f (i+1)) := by
    intro i hi
    refine ⟨line i hi,?_⟩
    by_cases h : arc E (f i) (f (i+1))
    · exact (mono hd _ _ (show (subgraph G E).adj _ _ from ⟨line i hi,h⟩)).2
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (show i ∈ missing from Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h⟩)))
  have cost : D.card ≤ E.card + missing.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have strict : E.card < D.card := by
    by_contra! h
    have he := Finset.eq_of_subset_of_card_le hd h
    rw [he] at bad
    exact bad ⟨_, walk_line f p, by omega⟩
  let Δ := score G A B γ D \ score G A B γ E
  have witness (i : missing) : ∃ t ∈ Δ,
      if t.1 then t.2.2 = i.val+γ else t.2.2 = n-i.val+γ := by
    obtain ⟨hi,hni⟩ := Finset.mem_filter.mp i.property
    have hl := Finset.mem_range.mp hi
    have a : Access (subgraph G E) A γ (f i) := by
      rcases base _ _ _ (.step (line _ hl)) le_rfl with ⟨m,wm,hm⟩|⟨g,_⟩
      · obtain ⟨u,hx',hy',hu⟩ := Hierarchy.Upper.line wm
        have hn : m = 1 := by
          by_contra h
          have eq : f i = f (i.val+1) := by rw [← hx',← hy', show m=0 by omega]
          have he := line _ hl
          rw [eq] at he
          exact G.noLoop _ he
        subst m
        have he := hu 0 (by decide)
        rw [hx',hy'] at he
        exact (hni he.2).elim
      · exact g
    exact charge hx hy w far bad hd hl.le a
      ⟨_,piece f p (Nat.zero_le _) hl.le,by omega⟩
      ⟨_,piece f p hl.le le_rfl,le_rfl⟩
  choose g hm hg using witness
  have inj : Function.Injective (fun i : missing => (⟨g i,hm i⟩ : Δ)) := by
    intro i j h
    have he : g i = g j := congrArg Subtype.val h
    have a := hg i
    have b := hg j
    rw [he] at a
    have := Finset.mem_range.mp (Finset.mem_filter.mp i.property).1
    have := Finset.mem_range.mp (Finset.mem_filter.mp j.property).1
    apply Subtype.ext
    split at a <;> split at b <;> first | contradiction | omega
  have hc : missing.card ≤ Δ.card := by simpa using Fintype.card_le_of_injective _ inj
  have e := Finset.card_sdiff_add_card_eq_card (score_incl G A B γ hd)
  exact ⟨D,hd,strict,by unfold Δ at hc; omega⟩

omit [Fintype V] in
theorem baseMono (base : Local G (subgraph G E) A 1 0 γ) (h : E ⊆ D) :
    Local G (subgraph G D) A 1 0 γ := by
  intro u v l w hl
  rcases base _ _ _ w hl with g|⟨⟨a,ha,h1⟩,⟨b,hb,h2⟩⟩
  · exact Or.inl (g.lift (mono h))
  · exact Or.inr ⟨⟨_,ha,h1.lift (mono h)⟩,⟨_,hb,h2.lift (mono h)⟩⟩

theorem purchase (base : Local G (subgraph G E) A 1 0 γ) (B : Set V) (L : ℕ) :
    ∃ D : Edges V, E ⊆ D ∧ D.card ≤ E.card + 2*((pairs G A B).card*(2*γ+1)) ∧
      Join G (subgraph G D) A B L (2*γ) (2*γ) := by
  let pool := (Finset.univ : Finset (Edges V)).filter fun D =>
    E ⊆ D ∧ D.card ≤ E.card + (score G A B γ D).card
  have non : pool.Nonempty := ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩
  obtain ⟨D,hD,hmax⟩ := Finset.exists_max_image pool Finset.card non
  obtain ⟨h,hc⟩ := (Finset.mem_filter.mp hD).2
  have aux (u v : V) (hu : u ∈ A) (hv : v ∈ A) (n : ℕ) (w : Shortest G u v n)
      (bad : ¬Near (subgraph G D) u v (n+2*γ)) : Access G B (n+2*γ) u := by
    by_contra hn
    obtain ⟨F,he,hl,hs⟩ := augment (baseMono base h) hu hv w hn bad
    exact hl.not_ge (hmax F (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans he,by omega⟩))
  refine ⟨D,h,hc.trans (Nat.add_le_add_left (score_le _ _ _ _ _) _),?_⟩
  intro u hu v hv m _ g
  obtain ⟨n,hn,w⟩ := g.min
  by_cases z : Near (subgraph G D) u v (n+2*γ)
  · exact Or.inl (z.weaken (by omega))
  · have rev : Shortest G v u n := by
      refine ⟨w.1.rev.mono (fun _ _ e => G.symm e),?_⟩
      exact fun _ p => w.2 _ (p.rev.mono (fun _ _ e => G.symm e))
    exact Or.inr ⟨(aux _ _ hu hv _ w z).more (by omega),
      (aux _ _ hv hu _ rev (fun p => z p.flip)).more (by omega)⟩
end
end Hierarchy.Upper
