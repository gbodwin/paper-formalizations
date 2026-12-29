import LightEFTSpanners.CorrectedPackingSimple

/-! Double the seed edges, using a bit to distinguish the two copies.
Every original cut has twice its cardinality in this network. -/
namespace LightEFTSpanners.Pack
open Finset HalfSupport SimpleGraph ConnectivityCuts Raw Raw.Binary LightSpanners
variable {n q : ℕ}

abbrev CopyKey (n : ℕ) := Bool × Key n
def duplicated (ks : List (Key n)) := ([false,true] ×ˢ ks)
def copies : Net (Fin n) (CopyKey n) := fun i => ends i.2

theorem copies_length (ks : List (Key n)) : (duplicated ks).length = 2*ks.length := by
  simp [duplicated,two_mul]

theorem copy_mem (ks : List (Key n)) (c : CopyKey n) :
    c ∈ (duplicated ks).toFinset ↔ c.2 ∈ ks := by
  rcases c with ⟨b,e⟩
  cases b <;> simp [duplicated]

theorem doubled (ks : List (Key n)) (S : Finset (Fin n)) :
    (boundary copies (duplicated ks).toFinset S).card =
      2*(boundary ends ks.toFinset S).card := by
  have he : boundary copies (duplicated ks).toFinset S =
      (univ : Finset Bool) ×ˢ boundary ends ks.toFinset S := by
    ext ⟨b,e⟩
    rw [boundary,mem_filter,copy_mem,mem_product,boundary,mem_filter]
    simp [copies,Across]
  rw [he,card_product,card_univ,Fintype.card_bool]

theorem copies_even (ks : List (Key n)) : EvenNet copies (duplicated ks).toFinset :=
  fun S => by rw [doubled]; exact even_two_mul _

theorem double_robust (ks : List (Key n)) {a b : Fin n}
    (h : (edgeGraph ks.toFinset).IsEdgeReachable q a b) :
    Robust copies (duplicated ks).toFinset (2*q) a b := by
  intro S hs
  rw [doubled]
  exact Nat.mul_le_mul_left _ ((robust_graph _ _ _).mpr h S hs)

def project (ks : List (Key n)) (A : Finset (CopyKey n)) :=
  ks.filter fun e => decide ((false,e) ∈ A ∨ (true,e) ∈ A)

def trimmed (ks : List (Key n)) (A : Finset (CopyKey n)) :=
  prune (canSpan ends) (project ks A)

theorem trimmed_spec (ks : List (Key n)) (A : Finset (CopyKey n)) :
    Forest ends (trimmed ks A) ∧ (∀ e ∈ trimmed ks A, e ∈ ks ∧ ∃ b, (b,e) ∈ A) ∧
      ∀ e ∈ project ks A, Spans ends (trimmed ks A) e := by
  obtain ⟨ha,hb,hc⟩ := prune_spec (canSpan_spec ends) (project ks A)
  refine ⟨ha,fun e he => ?_,hc⟩
  obtain ⟨hm,h⟩ := List.mem_filter.mp (hb e he)
  refine ⟨hm,?_⟩
  rcases of_decide_eq_true h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem project_joins {ks : List (Key n)} {A : Finset (CopyKey n)}
    (hA : A ⊆ (duplicated ks).toFinset) {a b : Fin n} (h : Robust copies A 1 a b) :
    (edgeGraph (trimmed ks A)).Reachable a b := by
  rw [← isEdgeReachable_one,← robust_graph]
  intro S hs
  obtain ⟨⟨c,e⟩,he⟩ := card_pos.mp (h S hs)
  obtain ⟨hc,hcr⟩ := mem_filter.mp he
  have hm : e ∈ project ks A := by
    refine List.mem_filter.mpr ⟨(copy_mem ks _).mp (hA hc),decide_eq_true ?_⟩
    cases c
    · exact Or.inl hc
    · exact Or.inr hc
  obtain ⟨f,hf,hfc⟩ := (trimmed_spec ks A).2.2 e hm S hcr
  exact card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,hfc⟩⟩

end LightEFTSpanners.Pack
