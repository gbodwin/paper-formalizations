import Restoration.Counting
import Restoration.Reduce

/-! A shortest interval admits an unrestricted minimum deletion set,
as well as the possibly larger subset of F obtained by FaultReduce. -/

namespace Restoration

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq E] {G : Graph V E}
variable {p : Path G} {F D : Finset E} {i j r : ℕ}

namespace Path

/-- The two matching certificates used on an interval. -/
def Certified (p : Path G) (F D : Finset E) (i j : ℕ) : Prop :=
  p.Valid D i j ∧
  Saturates D (neighbors G F (p.atV i) (p.atV j) (p.width i j)) ∧
  Saturates D (neighbors G F (p.atV j) (p.atV i) (p.width i j))

theorem Valid.minimum (v : p.Valid F i j) :
    ∃ D, p.Valid D i j ∧ ∀ T, p.Valid T i j → D.card ≤ T.card := by
  have h : ∃ n : ℕ, ∃ T, p.Valid T i j ∧ T.card = n := ⟨_, F, v, rfl⟩
  obtain ⟨D, hd, eq⟩ := Nat.find_spec h
  refine ⟨D, hd, fun T ht => ?_⟩
  rw [eq]
  exact Nat.find_min' h ⟨T, ht, rfl⟩

theorem Valid.min_certified (v : p.Valid F i j) (vd : p.Valid D i j)
    (minD : ∀ T, p.Valid T i j → D.card ≤ T.card) : p.Certified F D i j := by
  have ok : ∀ (x y : V) (A : Finset E),
      p.Intact (swapSet D A (neighbors G F x y (p.width i j))) i j :=
    fun x y A a lo hi => swapSet_avoids (v.1 a lo hi) (vd.1 a lo hi) A x y _ G
  refine ⟨vd, (hall_iff _ _).mp ?_, (hall_iff _ _).mp ?_⟩
  · intro A ha
    by_contra! h
    exact (swapSet_shrinks ha h).not_ge (minD _ ⟨ok _ _ A, lemma20 v.2 vd.2 A⟩)
  · intro A ha
    by_contra! h
    exact (swapSet_shrinks ha h).not_ge (minD _ ⟨ok _ _ A, (lemma20 v.2.rev vd.2.rev A).rev⟩)

/-- Strict excess for an augmented interval rejected by the existential test. -/
theorem Valid.rejected (v : p.Valid F i j) (bad : ¬ p.Replacement r i j) :
    ∃ D, r < D.card ∧ p.Certified F D i j := by
  obtain ⟨D, vd, minD⟩ := v.minimum
  exact ⟨D, lt_of_not_ge (fun h => bad ⟨D, h, vd⟩), v.min_certified vd minD⟩

variable (solver : Matcher E) (H : Distances G F) (K : Distances G ∅)

def result (p : Path G) (i j : ℕ) :=
  faultReduce solver H K (p.atV i) (p.atV j) (p.width i j)

theorem valid_result (v : p.Valid F i j) :
    let z := result solver H K p i j
    z.1 ⊆ F ∧ p.Certified F z.1 i j ∧ 1 ≤ z.2 ∧ z.2 ≤ F.card + 1 := by
  obtain ⟨hs, hb, hl, hr, ht⟩ := lemma24 solver H K v.2
  exact ⟨hs, ⟨⟨v.1.mono hs, hb⟩, hl, hr⟩, ht⟩

theorem no_shortcut_result (v : p.Valid F i j) (clean : p.Valid ∅ i j) :
    (result solver H K p i j).1 = ∅ := by
  obtain ⟨_, ⟨_, sat, _⟩, _⟩ := valid_result solver H K v
  apply card_eq_zero.mp
  apply Nat.eq_zero_of_le_zero
  change _ ≤ (∅ : Finset E).card
  apply sat.count
  intro e _ b hb
  obtain ⟨_, _, _, _, _, _, _, step, a, _, c, lt, _⟩ := mem_neighbors.mp hb
  have le := clean.2 (a.append (.cons step c)) (by simp)
  rw [← add_assoc] at le
  exact (lt.not_ge le).elim

end Path

namespace Rows

variable {δ : ℝ} (B : Rows p δ) (s : Side)

/-- Both the exact and the algorithmic certificates induce the same
per-light-interval lower bound on the number of distinct pairs. -/
theorem certified_count (hi : i < B.m) (light : B.Light s i)
    (cert : p.Certified F D (B.l i) (B.r i)) :
    D.card ≤ (B.charges s F i).card := by
  apply B.charge_lower s hi light
  cases s
  · exact cert.2.1
  · exact cert.2.2

theorem rejected_count (h : p.Valid F 0 p.n) (hi : i < B.m) (light : B.Light s i)
    (bad : ¬ p.Replacement r (B.l i) (B.r i)) :
    r < (B.charges s F i).card := by
  have v := h.sub (Nat.zero_le _) (B.ord i hi) (B.top i hi) le_rfl
  obtain ⟨D, hd, cert⟩ := v.rejected bad
  exact hd.trans_le (B.certified_count s hi light cert)

theorem faultReduce_count (solver : Matcher E) (H : Distances G F) (K : Distances G ∅)
    (h : p.Valid F 0 p.n) (hi : i < B.m) (light : B.Light s i)
    (bad : r < (Path.result solver H K p (B.l i) (B.r i)).1.card) :
    r < (B.charges s F i).card := by
  have v := h.sub (Nat.zero_le _) (B.ord i hi) (B.top i hi) le_rfl
  exact bad.trans_le (B.certified_count s hi light (Path.valid_result solver H K v).2.1)

end Rows
end
end Restoration
