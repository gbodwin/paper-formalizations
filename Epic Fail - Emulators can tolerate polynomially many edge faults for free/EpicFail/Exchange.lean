import EpicFail.Projection

noncomputable section
namespace EpicFail.Odd
variable {V : Type*} {E H : Edges V} {x y z u v : V} {l t : List V} {e : Sym2 V}

theorem Reach.refl (E : Edges V) (x : V) : Reach E x x := ⟨_,.nil _⟩

theorem Reach.symm (h : Reach E x y) : Reach E y x := by
  obtain ⟨_,p⟩ := h
  exact ⟨_,p.flip⟩

theorem Reach.trans (h : Reach E x y) (g : Reach E y z) : Reach E x z := by
  obtain ⟨_,p⟩ := h
  obtain ⟨_,q⟩ := g
  exact ⟨_,p.append q⟩

theorem Reach.edge (he : s(x,y) ∈ E) : Reach E x y := ⟨_,Route.single he⟩

@[simp] theorem edges_length (u : V) (l : List V) : (edges u l).length = l.length := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih => simp [edges,ih]

theorem vertex_of_edge (he : e ∈ edges u l) (hx : x ∈ e) : x ∈ u :: l := by
  induction l generalizing u with
  | nil => simp [edges] at he
  | cons a l ih =>
    rw [edges,List.mem_cons] at he
    rcases he with rfl|he
    · simp only [List.mem_cons,Sym2.mem_iff] at hx ⊢; tauto
    · exact List.mem_cons_of_mem _ (ih he)

theorem edge_nodup (hn : (u::l).Nodup) : (edges u l).Nodup := by
  induction l generalizing u with
  | nil => simp [edges]
  | cons a l ih =>
    obtain ⟨hu,ha⟩ := List.nodup_cons.mp hn
    rw [edges,List.nodup_cons]
    exact ⟨fun h => hu (vertex_of_edge h (by simp)),ih ha⟩

theorem reach_list (h : ∀ a ∈ edges u l, a ∈ E) : Reach E u (l.getLastD u) := by
  induction l generalizing u with
  | nil => exact Reach.refl _ _
  | cons v l ih =>
    rw [List.getLastD_cons]
    rw [edges] at h
    exact (Reach.edge (h _ (List.mem_cons_self ..))).trans
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- The other path may meet the first arbitrarily often. -/
theorem replace_edge (hn : (edges u l).Nodup) (he : s(x,y) ∈ edges u l)
    (h : ∀ a ∈ edges u l, a ≠ s(x,y) → a ∈ E) (alt : Reach E u (l.getLastD u)) :
    Reach E x y := by
  induction l generalizing u with
  | nil => simp [edges] at he
  | cons v l ih =>
    rw [edges] at hn he h
    rw [List.getLastD_cons] at alt
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp he with eq|he
    · have hv : Reach E v (l.getLastD v) := reach_list fun a ha =>
        h a (List.mem_cons_of_mem _ ha) (by rintro rfl; exact hne (eq ▸ ha))
      have hh := alt.trans hv.symm
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hh
      · exact hh.symm
    · have hv := Reach.edge (h s(u,v) (List.mem_cons_self ..)
        (fun eq => hne (eq.symm ▸ he)))
      exact ih hn he (fun a ha => h a (List.mem_cons_of_mem _ ha)) (hv.symm.trans alt)

variable [DecidableEq V] {B : Blocks V} {r : Sym2 V → ℕ} {k : ℕ}

theorem crossing_cycle (simple : ∀ x, s(x,x) ∉ H) (hn : (edges u l).Nodup)
    (he : e ∈ edges u l) (ht : e ∉ edges u t) (eq : l.getLastD u = t.getLastD u)
    (sub : ∀ a ∈ edges u l ++ edges u t, a ∈ H) :
    ∃ C ⊆ (edges u l ++ edges u t).toFinset, Cycle C ∧ e ∈ C := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    let S := (edges u l ++ edges u t).toFinset
    have ss : S ⊆ H := fun _ ha => sub _ (List.mem_toFinset.mp ha)
    apply cycle_of_reach (fun x h => simple x (ss h))
      (List.mem_toFinset.mpr (List.mem_append.mpr (.inl he)))
    refine replace_edge hn he ?_ ?_
    · exact fun a ha ne => Finset.mem_erase.mpr ⟨ne,
        List.mem_toFinset.mpr (List.mem_append.mpr (.inl ha))⟩
    · rw [eq]
      exact reach_list fun a ha => Finset.mem_erase.mpr ⟨fun heq => ht (heq ▸ ha),
        List.mem_toFinset.mpr (List.mem_append.mpr (.inr ha))⟩

/-- Lemma 6.1 in local form. Only blocks involving the distinguished
edge of the first path count. The second walk need not be simple. -/
theorem exchange (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r k B) (hn : (edges u l).Nodup) (he : e ∈ edges u l)
    (eq : l.getLastD u = t.getLastD u) (sub : ∀ a ∈ edges u l ++ edges u t, a ∈ H)
    (latest : ∀ a ∈ edges u l ++ edges u t, r a ≤ r e)
    (ok : (l.length+t.length ≤ 2*k ∧ ∀ a ∈ edges u l, (e,a) ∉ B) ∨
      (l.length+t.length ≤ k+1 ∧
        ∀ a ∈ edges u l, ∀ b ∈ edges u l, (e,a) ∈ B → (e,b) ∈ B → a = b)) :
    ∃ a ∈ edges u t, a = e ∨ (e,a) ∈ B := by
  by_cases ht : e ∈ edges u t
  · exact ⟨e,ht,.inl rfl⟩
  obtain ⟨C,hs,hc,heC⟩ := crossing_cycle simple hn he ht eq sub
  have len := (Finset.card_le_card hs).trans (List.toFinset_card_le _)
  rw [List.length_append,edges_length,edges_length] at len
  have mem : ∀ a ∈ C, a ∈ edges u l ++ edges u t := fun _ ha => List.mem_toFinset.mp (hs ha)
  have incl : C ⊆ H := fun _ ha => sub _ (mem _ ha)
  have hl : Last C r e := by
    refine ⟨heC,?_⟩
    intro a ha
    obtain ⟨ne,ha⟩ := Finset.mem_erase.mp ha
    exact lt_of_le_of_ne (latest _ (mem _ ha)) (fun h => ne (hi (incl ha) (incl heC) h))
  obtain ⟨long,short⟩ := hd.2 C incl hc e hl
  by_contra! bad
  have internal : ∀ a ∈ C, (e,a) ∈ B → a ∈ edges u l := by
    intro a ha pa
    exact (List.mem_append.mp (mem _ ha)).resolve_right fun g => (bad a g).2 pa
  rcases ok with ⟨le,no⟩|⟨le,atMost⟩
  · obtain ⟨a,ha,hb⟩ := long (len.trans le)
    exact no a (internal a ha hb) hb
  · obtain ⟨a,ha,b,hb,ne,pa,pb⟩ := short (len.trans le)
    exact ne (atMost a (internal a ha pa) b (internal b hb pb) pa pb)

end EpicFail.Odd
