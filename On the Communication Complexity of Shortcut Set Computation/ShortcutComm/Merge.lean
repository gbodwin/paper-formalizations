import ShortcutComm.Stack

/-! Contracting the interval between a selected tail and a head lower on
the stack. The head is retained as the public representative. -/

namespace ShortcutComm.SCC
noncomputable section
variable {V : Type} [DecidableEq V] {x y z : V} {s : State V} {p q : List V}
  {G : Graph V} {M : Finset V}

def merge (s : State V) (M : Finset V) (y : V) : State V :=
  ⟨fun a => if s.rep a ∈ M then y else s.rep a, s.live \ M, s.time⟩

theorem represents_merge (h : Represents G s.rep) (hy : s.rep y = y)
    (hw : ∀ a ∈ M, Reach G a y ∧ Reach G y a) : Represents G (merge s M y).rep := by
  refine ⟨?_,?_,?_⟩
  · intro a
    by_cases ha : s.rep a ∈ M <;> simp [merge,ha,hy,h.fixed a]
  · intro a
    simp only [merge]
    split
    · rename_i h'
      exact (h.into a).trans (hw _ h').1
    · exact h.into a
  · intro a
    simp only [merge]
    split
    · rename_i h'
      exact (hw _ h').2.trans (h.fromRep a)
    · exact h.fromRep a

theorem survives (hy : y ∈ s.live) (hn : y ∉ M) (h : (merge s M y).rep x ∉ (merge s M y).live) :
    s.rep x ∉ s.live := by
  by_cases ha : s.rep x ∈ M
  · simp [merge,ha,hy,hn] at h
  · simpa [merge,ha] using h

theorem OK.merge (h : OK G s p) (hm : M ⊆ s.live)
    (hy : y ∈ s.live) (hn : y ∉ M) (hw : ∀ a ∈ M, Reach G a y ∧ Reach G y a)
    (hd : ∀ a ∈ p, a ∉ M) : OK G (SCC.merge s M y) p := by
  refine ⟨represents_merge h.repr (h.active y hy) hw,?_,?_,h.simple,?_,?_⟩
  · intro a ha
    obtain ⟨hl,he⟩ := Finset.mem_sdiff.mp ha
    simp [SCC.merge,h.active _ hl,he]
  · exact fun a ha => Finset.mem_sdiff.mpr ⟨h.stack a ha,hd a ha⟩
  · intro a b e
    have h1 := h.chain a b e
    obtain ⟨u,v,hp⟩ := e
    have ha : a ∈ p := by simp [hp]
    have hb : b ∈ p := by simp [hp]
    obtain ⟨hneq,i,j,he,hi,hj⟩ := h1
    exact ⟨hneq,i,j,he,by simp [SCC.merge,hi,hd b hb],by simp [SCC.merge,hj,hd a ha]⟩
  · intro u v e hu
    have h1 := survives hy hn hu
    obtain ⟨h2,h3⟩ := h.closed u v e h1
    have h4 : s.rep u ∉ M := fun ha => h1 (hm ha)
    have h5 : s.rep v ∉ M := fun ha => h2 (hm ha)
    simpa [SCC.merge,h4,h5,h2] using h3

omit [DecidableEq V] in
theorem OK.suffix (h : OK G s (q ++ p)) : OK G s p := by
  induction q with
  | nil => exact h
  | cons z q ih => exact ih h.tail

theorem OK.contract (h : OK G s ((x :: q) ++ y :: p)) (e : cond s.rep G x y) :
    OK G (SCC.merge s (x :: q).toFinset y) (y :: p) ∧
    potential (SCC.merge s (x :: q).toFinset y) (y :: p) <
      potential s ((x :: q) ++ y :: p) := by
  have hs := h.suffix
  obtain ⟨hu,_,hd⟩ := List.nodup_append.mp h.simple
  have hm : (x :: q).toFinset ⊆ s.live :=
    fun a ha => h.stack a (List.mem_append_left _ (List.mem_toFinset.mp ha))
  have hn (a : V) (ha : a ∈ y :: p) : a ∉ (x :: q).toFinset :=
    fun h' => hd a (List.mem_toFinset.mp h') a ha rfl
  refine ⟨hs.merge hm (hs.stack y List.mem_cons_self) (hn _ List.mem_cons_self) ?_ hn,?_⟩
  · intro a ha
    have ha' := List.mem_toFinset.mp ha
    have hay := (List.pairwise_append.mp h.order).2.2 a ha' y List.mem_cons_self
    have hax : Reach G a x := by
      rcases List.mem_cons.mp ha' with he | hq
      · subst a; exact .refl _
      · exact h.path (List.mem_append_left _ hq)
    exact ⟨hax.trans (h.repr.sound x y e),hay⟩
  · have hl := h.length_le
    simp only [potential,SCC.merge,Finset.card_sdiff_of_subset hm,
      List.toFinset_card_of_nodup hu,List.length_append,List.length_cons] at hl ⊢
    omega

end
end ShortcutComm.SCC
