import Detour.Lower
import VeryFaulty.Sourcewise
namespace VeryFaulty.Detour
open Source Finset

/-- Retain just the off-diagonal faults in the mixed model of Theorem 2.1.
An input loop can always be skipped at no cost to a shortest path. -/
def cuts {A : Type} [DecidableEq A] (F : Edges A) := F.filter fun e => e.1 ≠ e.2

theorem clip {A : Type} [DecidableEq A] {G F : Edges A} {s t : A} {m : ℕ}
    (p : Path (InGraph (G \ F)) s t m) :
    ∃ b ≤ m, Path (alive (InGraph G) false (cuts F)) s t b := by
  induction p with
  | nil => exact ⟨0,le_rfl,.nil _⟩
  | @step x y t m e _ ih =>
    obtain ⟨b,hb,q⟩ := ih
    by_cases same : x = y
    · subst x; exact ⟨b,by omega,q⟩
    obtain ⟨yes,no⟩ := mem_sdiff.mp e
    refine ⟨b+1,by omega,.step ⟨yes,?_⟩ q⟩
    rintro ⟨u,v⟩ h
    obtain ⟨f,ne⟩ := mem_filter.mp h
    simp only [hit]
    rintro (⟨a,_⟩|⟨rfl,rfl⟩|⟨bad,_⟩)
    · exact ne a
    · exact no f
    · contradiction

/-- Replacement for the directed upper bound at v1 L87. This specializes
Theorem 2.1 in exactly the same Preserves model as no_linear. -/
theorem repaired {A : Type} [Fintype A] [DecidableEq A] (G : Edges A) (s t : A) :
    ∃ H, Preserves G H s t ∧ H.card^2 ≤
      (32*Fintype.card A*logBudget (Fintype.card A) 1)^2 * Fintype.card A := by
  obtain ⟨H,ok,cap⟩ := theorem21 (InGraph G) false {s} 1 (by simp [Valid])
  refine ⟨H,⟨?_,?_⟩,by simpa using cap⟩
  · rintro ⟨x,y⟩ h
    exact ok.1 (.inl h : arcs false H x y)
  intro F _ small m p
  obtain ⟨b,hb,q⟩ := clip p
  obtain ⟨l,hl,best⟩ := shortest q
  have keep := ok.2 (mem_singleton_self _) (cuts F) ((card_filter_le _ _).trans small) best
  suffices ∀ {x y : A} {a : ℕ}, Path (alive (arcs false H) false (cuts F)) x y a →
      ∃ c ≤ a, Path (InGraph (H \ F)) x y c by
    obtain ⟨c,hc,r⟩ := this keep
    exact ⟨c,hc.trans (hl.trans hb),r⟩
  intro x y a walk
  induction walk with
  | nil => exact ⟨_,le_rfl,.nil _⟩
  | @step x y _ _ e _ ih =>
    obtain ⟨b,hb,r⟩ := ih
    by_cases eq : x = y
    · subst x; exact ⟨b,by omega,r⟩
    refine ⟨b+1,by omega,.step (mem_sdiff.mpr ⟨by simpa [arcs] using e.1,?_⟩) r⟩
    intro f
    exact e.2 (x,y) (mem_filter.mpr ⟨f,eq⟩) (.inr (.inl ⟨rfl,rfl⟩))

end VeryFaulty.Detour
