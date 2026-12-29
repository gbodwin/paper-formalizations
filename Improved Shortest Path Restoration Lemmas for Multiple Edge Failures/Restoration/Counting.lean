import Restoration.Geometry
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Restoration

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq E] {G : Graph V E}
variable {p : Path G} {F : Finset E} {δ : ℝ}

namespace Rows

variable (B : Rows p δ) (s : Side)

def visits (F : Finset E) (u : V) :=
  (range B.m).filter fun i => B.Light s i ∧ B.Sees s F i u

def appearances (F : Finset E) (b : E) :=
  (range B.m).filter fun i => B.Pair s F i b

def charges (F : Finset E) (i : ℕ) :=
  F.filter fun b => B.Pair s F i b

theorem visits_le (h : p.Valid F 0 p.n) (lb : ∀ e, δ ≤ G.w e) (u : V) :
    (B.visits s F u).card ≤ 2 := by
  let I := B.visits s F u
  by_cases hn : I.Nonempty
  · let a := I.min' hn
    have ha : a ∈ I := min'_mem _ hn
    have sa := (mem_filter.mp ha).2
    have sub : I ⊆ {a, a+1} := by
      intro j hj
      have le : a ≤ j := min'_le _ _ hj
      obtain ⟨inrange, lj, sees⟩ := mem_filter.mp hj
      have ngap : ¬ a+2 ≤ j := fun gap =>
        B.clash s h lb (mem_range.mp inrange) gap sa.1 lj sa.2 sees
      simp only [mem_insert, mem_singleton]
      omega
    exact (card_le_card sub).trans card_le_two
  · rw [show B.visits s F u = ∅ from not_nonempty_iff_eq_empty.mp hn]
    simp

theorem four (h : p.Valid F 0 p.n) (lb : ∀ e, δ ≤ G.w e) (b : E) :
    (B.appearances s F b).card ≤ 4 := by
  have hs : B.appearances s F b ⊆ B.visits s F (G.src b) ∪ B.visits s F (G.dst b) := by
    intro i hi
    obtain ⟨ir, _, _, li, hit⟩ := mem_filter.mp hi
    rcases hit with a | a
    · exact mem_union_left _ (mem_filter.mpr ⟨ir, li, a⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ir, li, a⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (B.visits_le s h lb _) (B.visits_le s h lb _)))

/-- Lemma 21, for the one-unit overlap. -/
theorem lemma21 (U : Rows p 1) (h : p.Valid F 0 p.n) (unit : UnitWeights G) (b : E) :
    (U.appearances s F b).card ≤ 4 :=
  U.four s h (fun e => (unit e).ge) b

/-- Lemma 23, with no overlap in weighted length. -/
theorem lemma23 (W : Rows p 0) (h : p.Valid F 0 p.n) (b : E) :
    (W.appearances s F b).card ≤ 4 :=
  W.four s h G.nn b

theorem double_count (F : Finset E) :
    (∑ i ∈ range B.m, (B.charges s F i).card) = ∑ b ∈ F, (B.appearances s F b).card := by
  unfold charges appearances
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]

/-- Corollary 22 in either direction. No greedy hypothesis. -/
theorem corollary22 (h : p.Valid F 0 p.n) (lb : ∀ e, δ ≤ G.w e) :
    (∑ i ∈ range B.m, (B.charges s F i).card) ≤ 4 * F.card := by
  rw [B.double_count]
  calc
    _ ≤ ∑ _b ∈ F, 4 := Finset.sum_le_sum (fun b _ => B.four s h lb b)
    _ = _ := by simp [Nat.mul_comm]

/-- Each saturated matching charges at least as many distinct faults
as there are generators. This works in both directions. -/
theorem charge_lower {i : ℕ} {D : Finset E} (hi : i < B.m) (li : B.Light s i)
    (sat : Saturates D (neighbors G F (p.atV (B.start s i)) (p.atV (B.stop s i))
      (B.size i))) : D.card ≤ (B.charges s F i).card := by
  apply sat.count
  intro e _ b hb
  have base := mem_neighbors.mp hb
  exact mem_filter.mpr ⟨base.1, hi, base.1, li, base.atFault⟩

/-- Definition 16. The last piece has no augmented interval. -/
def ordinary (p : Path G) (unit : UnitWeights G) (m : ℕ) (cut : ℕ → ℕ)
    (mono : Monotone cut) (endAt : cut (m+1) = p.n)
    (positive : ∀ i ≤ m, cut i < cut (i+1)) : Rows p 1 where
  m := m
  l := cut
  r i := cut (i+1) + 1
  ord i _ := (mono (Nat.le_succ i)).trans (Nat.le_succ _)
  top i hi := by
    rw [← endAt]
    exact (positive (i+1) hi).trans_le (mono (by omega))
  ml _ _ h _ := mono h
  mr _ _ h _ := Nat.succ_le_succ (mono (Nat.succ_le_succ h))
  join i hi := p.unit_step unit (by
    rw [← endAt]
    exact (positive (i+1) (by omega)).trans_le (mono (by omega)))

/-- Section 5. Each boundary traverses the exceptional edge immediately
after the accepted subpath. The final subpath can be empty. -/
def weighted (p : Path G) (m : ℕ) (cut : ℕ → ℕ)
    (mono : Monotone cut) (last : cut m ≤ p.n) : Rows p 0 where
  m := m
  l := cut
  r i := cut (i+1)
  ord i _ := mono (Nat.le_succ i)
  top _ hi := (mono hi).trans last
  ml _ _ h _ := mono h
  mr _ _ h _ := mono (Nat.succ_le_succ h)
  join _ _ := (add_zero _).symm

end Rows
end
end Restoration
