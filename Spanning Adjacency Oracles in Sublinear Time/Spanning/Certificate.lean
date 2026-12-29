import Spanning.Forest

/-! Printed pp. 9–10. Iterating arbitrary residual spanning subgraphs.
A layer may be a forest, or the new YES answers of an oracle. -/
namespace Spanning
open Finset
variable {V : Type} [DecidableEq V] {G H J : Graph V} {k : ℕ}

inductive Layers : Graph V → ℕ → Graph V → Prop
| zero (G : Graph V) : Layers G 0 ∅
| step {G H J : Graph V} {k : ℕ} : Spans G H → Layers (G \ H) k J →
    Layers G (k+1) (H ∪ J)

theorem Layers.subset (l : Layers G k H) : H ⊆ G := by
  induction l with
  | zero => exact empty_subset _
  | step h _ ih => exact union_subset h.1 (Subset.trans ih sdiff_subset)

theorem Layers.certificate (l : Layers G k H) : Certificate G H k := by
  refine ⟨l.subset, ?_⟩
  intro F hF small
  have sub : H \ F ⊆ G \ F :=
    fun _ he => mem_sdiff.mpr ⟨l.subset (mem_sdiff.mp he).1, (mem_sdiff.mp he).2⟩
  clear hF
  induction l generalizing F with
  | zero => omega
  | @step A B C i h t ih =>
    apply spans_of_edges sub
    intro e he
    obtain ⟨ha,hf⟩ := mem_sdiff.mp he
    by_cases hb : e ∈ B
    · exact .edge (mem_sdiff.mpr ⟨mem_union_left _ hb,hf⟩)
    by_cases dis : Disjoint F B
    · have s : B ⊆ (B ∪ C) \ F := fun _ b =>
        mem_sdiff.mpr ⟨mem_union_left _ b,fun f => disjoint_left.mp dis f b⟩
      exact ((h.2 _ _).mp (Reach.edge ha)).mono s
    obtain ⟨x,xf,xb⟩ := not_disjoint_iff.mp dis
    have lt : (F \ B).card < F.card := by
      apply card_lt_card
      exact ⟨sdiff_subset,fun f => (mem_sdiff.mp (f xf)).2 xb⟩
    have subc : C \ (F \ B) ⊆ (A \ B) \ (F \ B) :=
      fun _ hc => mem_sdiff.mpr ⟨t.subset (mem_sdiff.mp hc).1,(mem_sdiff.mp hc).2⟩
    have r := ih (F \ B) (by omega) subc
    have u : C \ (F \ B) ⊆ (B ∪ C) \ F := by
      intro v hv
      obtain ⟨vc,vn⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨mem_union_right _ vc, fun vf =>
        vn (mem_sdiff.mpr ⟨vf,(mem_sdiff.mp (t.subset vc)).2⟩)⟩
    exact ((r.2 _ _).mp (Reach.edge (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,hb⟩,
      fun ef => hf (mem_sdiff.mp ef).1⟩))).mono u

/-- Every actual SSS run on the residual graph is a valid layer (Lemma 2.8).
Layer bookkeeping concerns *new* answers, so duplicates have no effect. -/
inductive Stages : Graph V → ℕ → Graph V → Prop
| zero (G : Graph V) : Stages G 0 ∅
| step {G J : Graph V} {k : ℕ} {s : State V} :
    State.Built G s → Stages (G \ State.output G s) k J →
    Stages G (k+1) (State.output G s ∪ J)

theorem lemma_2_8 (h : Stages G k H) : Certificate G H k := by
  apply Layers.certificate
  induction h with
  | zero => exact .zero _
  | step a _ ih => exact .step (State.lemma_2_4 a) ih

variable [Fintype V]
theorem forest_exists (G : Graph V) :
    ∃ s : State V, s.Built G ∧ Spans G s.saved := by
  suffices ∀ (m : ℕ) (s : State V), s.Built G → s.roots.card ≤ m →
      ∃ t : State V, t.Built G ∧ Spans G t.saved from
    this _ State.start .init le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro s h le
    by_cases done : ∀ e ∈ G, s.label e.1 = s.label e.2
    · exact ⟨s,h, spans_of_edges h.subset fun e he => h.sound _ _ (done e he)⟩
    obtain ⟨e,he⟩ := not_forall.mp done
    obtain ⟨hg,ne⟩ := not_imp.mp he
    exact ih _ (lt_of_lt_of_le (s.decrease e ne) le) _ (.add h hg ne) le_rfl

/-- Direct proof of the cited Theorem 1.2, including disconnected graphs. -/
theorem theorem_1_2 (G : Graph V) (k : ℕ) :
    ∃ H, Certificate G H k ∧ H.card ≤ k * (Fintype.card V - 1) := by
  suffices ∃ H, Layers G k H ∧ H.card ≤ k * (Fintype.card V - 1) by
    obtain ⟨H,h,l⟩ := this
    exact ⟨H,h.certificate,l⟩
  induction k generalizing G with
  | zero => exact ⟨∅,.zero _,by simp⟩
  | succ i ih =>
    obtain ⟨s,b,h⟩ := forest_exists G
    obtain ⟨J,j,a⟩ := ih (G \ s.saved)
    refine ⟨_,.step h j,?_⟩
    rw [Nat.succ_mul]
    exact le_trans (card_union_le _ _) (by rw [Nat.add_comm]; exact Nat.add_le_add a b.forest_bound)

end Spanning
