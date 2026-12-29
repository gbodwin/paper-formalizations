import Restoration.Greedy

/-! Corollary 3 and the metric specialization following Theorem 6. -/

namespace Restoration

open Finset

variable {V E : Type} [DecidableEq E] {G : Graph V E} {p : Path G}
variable {f k r : ℕ}

/-- Statement of the cited Theorem 2 on the ambient graph with the
set D already removed. Its k further failures lie in T. -/
def Original (G : Graph V E) : Prop :=
  ∀ (p : Path G) (D T : Finset E) (k : ℕ), Disjoint T D → T.card ≤ k →
    p.Valid (D ∪ T) 0 p.n →
    ∃ cut : ℕ → ℕ, cut 0 = 0 ∧ cut (k+1) = p.n ∧
      ∀ i < k+1, cut i ≤ cut (i+1) ∧ p.Valid D (cut i) (cut (i+1))

/-- Corollary 3 reduces to Theorem 2 [ABBK+02]. The original failure
set may be smaller than the budget f. -/
theorem corollary3 (cited : UnitWeights G → Original G) (unit : UnitWeights G)
    (le : k ≤ f) (h : p.Replacement f 0 p.n) : p.Partition (k+1) (f-k) 0 p.n := by
  obtain ⟨F, card, hv⟩ := h
  obtain ⟨D, sub, count⟩ := exists_subset_card_eq (show F.card - k ≤ F.card by omega)
  have union : D ∪ (F \ D) = F := by
    ext e
    rw [mem_union, mem_sdiff]
    exact ⟨fun h => h.elim (@sub e) And.left, fun he =>
      or_iff_not_imp_left.mpr (fun hd => ⟨he, hd⟩)⟩
  have dis : Disjoint (F \ D) D :=
    disjoint_left.mpr (fun _ he => (mem_sdiff.mp he).2)
  have size : (F \ D).card ≤ k := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨cut, zero, endAt, pieces⟩ := cited unit p D (F \ D) k dis size (union.symm ▸ hv)
  refine ⟨cut, zero, endAt, fun i hi => ?_⟩
  exact ⟨(pieces i hi).1, D, by omega, (pieces i hi).2⟩

def TightEdges (G : Graph V E) : Prop :=
  ∀ e, Bound G ∅ (G.src e) (G.dst e) (G.w e)

theorem tight_step (tight : TightEdges G) (p : Path G) (i : ℕ) (hi : i < p.n) :
    p.Valid ∅ i (i+1) := by
  obtain ⟨e, _, step, length⟩ := p.step i hi
  have w : p.width i (i+1) = G.w e := by rw [Path.width, length]; linarith
  refine ⟨fun _ _ _ => by simp, ?_⟩
  rw [w]
  rcases step with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
    exact tight e
  · rw [a, b]
    exact (tight e).rev

/-- Weighted alternating pattern. The ith exceptional edge ends at
cut (i+1), so the preceding accepted interval ends one step earlier. -/
structure Alternating (p : Path G) (m r : ℕ) where
  cut : ℕ → ℕ
  zero : cut 0 = 0
  last : cut m ≤ p.n
  step : ∀ i < m, cut i < cut (i+1) ∧ cut (i+1) ≤ p.n ∧
    p.Replacement r (cut i) (cut (i+1) - 1)
  final : p.Replacement r (cut m) p.n

def Greedy.alternating (g : Greedy (p.Replacement r) p.n 1 0) :
    Alternating p g.m r where
  cut := g.cut
  zero := g.first
  last := (g.mono (Nat.le_succ _)).trans_eq g.finish
  step i hi := ⟨g.strict i hi, (g.mono (by omega : i+1 ≤ g.m+1)).trans_eq g.finish, g.pass i hi⟩
  final := g.final

/-- Metric simplification on p. 3. Each of m exceptional edges can
be counted as an ordinary piece with no deletions. -/
theorem Alternating.metric {m : ℕ} (a : Alternating p m r) (tight : TightEdges G) :
    p.Partition (2*m+1) r 0 p.n := by
  let c := fun j : ℕ => if j % 2 = 0 then a.cut (j/2)
    else if j = 2*m+1 then p.n else a.cut (j/2+1) - 1
  have even : ∀ i, c (2*i) = a.cut i := by
    intro i
    unfold c
    simp only [show 2*i % 2 = 0 by omega, ↓reduceIte, show 2*i/2 = i by omega]
  have odd : ∀ i < m, c (2*i+1) = a.cut (i+1) - 1 := by
    intro i hi
    unfold c
    simp [hi.ne, show (2*i+1)/2 = i by omega]
  have finish : c (2*m+1) = p.n := by
    unfold c
    simp
  refine ⟨c, (even 0).trans a.zero, finish, ?_⟩
  intro j hj
  by_cases last : j = 2*m
  · rw [last, finish, even]
    exact ⟨a.last, a.final⟩
  let i := j/2
  have il : i < m := by unfold i; omega
  obtain ⟨lt, top, ok⟩ := a.step i il
  rcases show j = 2*i ∨ j = 2*i+1 by unfold i; omega with eq | eq
  · rw [eq, even, odd i il]
    exact ⟨by omega, ok⟩
  · rw [eq, odd i il, show 2*i+1+1 = 2*(i+1) by omega, even]
    have hv := tight_step tight p (a.cut (i+1) - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a.cut (i+1))] at hv
    exact ⟨by omega, ∅, by simp, hv⟩

end Restoration
