import Spanning.Certificate

/-! Printed pp. 2, 9–10 and 12–13. Boolean cuts and their surviving edges. -/
namespace Spanning
open Finset
variable {V : Type} {G H : Graph V} {k : ℕ}

def cross (G : Graph V) (c : V → Bool) := G.filter fun e => c e.1 ≠ c e.2

theorem constant_on_walk {x y : V} {c : V → Bool} (h : Reach G x y)
    (p : ∀ e ∈ G, c e.1 = c e.2) : c x = c y := by
  obtain ⟨_,w⟩ := h
  induction w with
  | nil => rfl
  | edge he => exact p _ he
  | rev _ a => exact a.symm
  | join _ _ a b => exact a.trans b

theorem must_cross {c : V → Bool} {x y : V} (h : Reach G x y) (ne : c x ≠ c y) :
    (cross G c).Nonempty := by
  by_contra empty
  exact ne (constant_on_walk h fun e he => by
    by_contra n
    exact empty ⟨e,mem_filter.mpr ⟨he,n⟩⟩)

/-- The single planted edge has to be accepted on every successful run.
No assumptions on the distribution of cliques or probes. -/
theorem bridge_required (h : Spans G H) {c : V → Bool} {e : V × V}
    (one : cross G c = {e}) : e ∈ H := by
  have he : e ∈ cross G c := one.symm ▸ mem_singleton_self _
  obtain ⟨hg,n⟩ := mem_filter.mp he
  obtain ⟨f,hf⟩ := must_cross ((h.2 _ _).mp (Reach.edge hg)) n
  obtain ⟨fh,fn⟩ := mem_filter.mp hf
  have fone : f ∈ cross G c := mem_filter.mpr ⟨h.1 fh,fn⟩
  rw [one,mem_singleton] at fone
  exact fone ▸ fh

variable [DecidableEq V]
theorem certificate_cut (h : Certificate G H k) (c : V → Bool) :
    min k (cross G c).card ≤ (cross H c).card := by
  by_cases enough : k ≤ (cross H c).card
  · exact le_trans (min_le_left _ _) enough
  have sub : cross H c ⊆ G := Subset.trans (filter_subset _ _) h.1
  have rem := h.2 _ sub (Nat.lt_of_not_ge enough)
  apply le_trans (min_le_right _ _)
  apply card_le_card
  intro e he
  obtain ⟨eg,ne⟩ := mem_filter.mp he
  by_contra bad
  have r := (rem.2 _ _).mp (Reach.edge (mem_sdiff.mpr ⟨eg,bad⟩))
  obtain ⟨f,hf⟩ := must_cross r ne
  obtain ⟨hm,hn⟩ := mem_filter.mp hf
  obtain ⟨fh,miss⟩ := mem_sdiff.mp hm
  exact miss (mem_filter.mpr ⟨fh,hn⟩)

theorem of_cut (sub : H ⊆ G)
    (p : ∀ c, min k (cross G c).card ≤ (cross H c).card) : Certificate G H k := by
  classical
  refine ⟨sub,fun F _ lt => spans_of_edges (fun _ h =>
    mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩) ?_⟩
  intro e he
  by_contra no
  let c : V → Bool := fun v => decide (Reach (H \ F) e.1 v)
  have cut : cross H c ⊆ F := by
    intro f hf
    obtain ⟨fh,ne⟩ := mem_filter.mp hf
    by_contra nf
    have t : Reach (H \ F) f.1 f.2 := Reach.edge (mem_sdiff.mpr ⟨fh,nf⟩)
    have iffR : Reach (H \ F) e.1 f.1 ↔ Reach (H \ F) e.1 f.2 :=
      ⟨fun a => a.trans t,fun a => a.trans t.symm⟩
    exact ne (by simp [c,iffR])
  have le := card_le_card cut
  have gt : (cross H c).card < (cross G c).card := by
    apply card_lt_card
    refine ⟨fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
      fun back => (mem_sdiff.mp he).2 (cut (back ?_))⟩
    exact mem_filter.mpr ⟨(mem_sdiff.mp he).1,by simp [c,Reach.refl,no]⟩
  have := p c
  omega

/-- Claim 2.1, stronger version allowing arbitrary spanning layers. -/
theorem claim_2_1 (h : Layers G k H) :
    Certificate G H k ∧ ∀ c, min k (cross G c).card ≤ (cross H c).card :=
  ⟨h.certificate,certificate_cut h.certificate⟩

end Spanning
