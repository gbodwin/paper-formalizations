import LightEFTSpanners.CorrectedPackingSearch

/-! A missing height isolates a nonempty set of edges spanned by
every color using only edges of that same set. All of these edges
can be contracted together, including parallel copies. -/
namespace LightEFTSpanners.Pack
open Finset
variable {V E : Type*} {k : ℕ} [DecidableEq E]

def gap (D : Finset E) (p : Paint E k) :=
  ((List.range (D.card+1)).find? fun t => decide (t ∉ D.image p.level)).getD 0

def block (D : Finset E) (p : Paint E k) := high p.level D (gap D p + 1)

def Common (G : Net V E) (B : Finset E) (A : Fin k → Finset E) :=
  (∀ i, A i ⊆ B) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
  ∀ e ∈ B, ∀ i, Spans G (A i) e

def inside (p : Paint E k) (B : Finset E) (i : Fin k) := p.tree i ∩ B

variable {G : Net V E} {D : Finset E} {p : Paint E k}

omit [DecidableEq E] in
theorem gap_spec (D : Finset E) (p : Paint E k) :
    gap D p ≤ D.card ∧ gap D p ∉ D.image p.level := by
  unfold gap
  cases he : (List.range (D.card+1)).find? (fun t => decide (t ∉ D.image p.level)) with
  | none =>
    have hsub : range (D.card+1) ⊆ D.image p.level := by
      intro t ht
      have h := List.find?_eq_none.mp he t (List.mem_range.mpr (mem_range.mp ht))
      simpa using h
    have hle := (card_le_card hsub).trans card_image_le
    rw [card_range] at hle
    omega
  | some t =>
    have ht := List.mem_range.mp (List.mem_of_find?_eq_some he)
    have hm := List.find?_some he
    exact ⟨Nat.le_of_lt_succ ht,of_decide_eq_true hm⟩

theorem block_common (h : Sound G D p) : Common G (block D p) (inside p (block D p)) := by
  refine ⟨fun _ => inter_subset_right,fun _ _ hn =>
    (h.disj hn).mono inter_subset_left inter_subset_left,?_⟩
  intro e he i
  obtain ⟨hem,hlev⟩ := mem_filter.mp he
  apply (h.spans e hem (gap D p) hlev i).mono
  intro f hf
  obtain ⟨hfi,hft⟩ := mem_filter.mp hf
  have hfd := h.sub i hfi
  have hne : gap D p ≠ p.level f :=
    fun heq => (gap_spec D p).2 (mem_image.mpr ⟨f,hfd,heq.symm⟩)
  exact mem_inter.mpr ⟨hfi,mem_filter.mpr ⟨hfd,lt_of_le_of_ne hft hne⟩⟩

omit [DecidableEq E] in
theorem Done.dichotomy (hd : Done D p) :
    (block D p).Nonempty ∨ (∀ e ∈ D, ∃ i, e ∈ p.tree i) := by
  rcases hd with h | ⟨e,he,hh⟩
  · exact Or.inr h
  · exact Or.inl ⟨e,mem_filter.mpr ⟨he,(gap_spec D p).1.trans_lt hh⟩⟩

end LightEFTSpanners.Pack
