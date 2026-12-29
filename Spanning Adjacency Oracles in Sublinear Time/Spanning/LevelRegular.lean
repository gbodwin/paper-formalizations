import Spanning.LevelEarly
import Spanning.LevelSize

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} {p : Schedule I} {A B : ℕ}

/-- Events defined before conditioning on finalization. The last round
has no selected clusters and needs only the count and row conditions. -/
structure Regular (p : Schedule I) (A B : ℕ) : Prop where
  last : (survivors p (p.rounds-1)).card ≤ A
  many : ∀ t, t+1 < p.rounds → ∀ v,
    A < (near p t v).card → B ≤ (marked p t v).card
  selected : ∀ t, t+1 < p.rounds → ∀ v,
    B ≤ (pool p t v).card → ∃ w ∈ p.sample t v, w ∈ pool p t v
  dense : ∀ t, t < p.rounds → ∀ v c, B ≤ (adjacent p t v c).card →
    ∃ w ∈ p.sample t v, w ∈ adjacent p t v c

theorem Regular.sparse (h : Regular p A B) : SparseAtStop p A B := by
  constructor
  · intro v
    have lt := stop_lt p v
    by_cases early : stop p v+1 < p.rounds
    · by_contra! bad
      have q := (h.many _ early v bad).trans (marked_le p _ v)
      obtain ⟨w,a,b⟩ := h.selected _ early v q
      exact missed_pool p v w a b
    · have e : stop p v = p.rounds-1 := by omega
      rw [e]
      exact (card_le_card (near_survivors p _ v)).trans h.last
  · intro v c _ z
    obtain ⟨w,a,b⟩ := h.dense _ (stop_lt p v) v c z
    exact ⟨w,a,mem_group.mp (mem_filter.mp b).1⟩

theorem conditional_size (h : Regular p A B) (bp : 0 < B) :
    let H := I.graph.filter fun e => lookup p e
    Spanner I.graph H (2*p.rounds-1) ∧ H.card ≤ n*(p.rounds+A*B) :=
  ⟨(lemma_six p).1,size_at_stop h.sparse bp⟩

end Spanning.Levels
