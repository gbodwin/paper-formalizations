import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pages 14–15. Counting in the approved repair of Lemma 5.4.
The graph-to-walk estimates are explicit inputs, not implicit consequences of
selecting emulator edges with endpoints on a common critical path. -/

namespace OptimalInner.Expansion

variable {P E C : Type} [DecidableEq C]

/-- Shared counting principle. Only the demands must be disjoint.
An edge expansion may contribute to several demands. -/
theorem charge (paths : Finset P) (edges : Finset E)
    (demand : P → Finset C) (supply : E → Finset C)
    (indep : (paths : Set P).PairwiseDisjoint demand)
    (cover : paths.biUnion demand ⊆ edges.biUnion supply)
    (scale lo hi : ℕ)
    (lower : ∀ i ∈ paths, lo ≤ scale * (demand i).card)
    (upper : ∀ e ∈ edges, scale * (supply e).card ≤ hi) :
    paths.card * lo ≤ edges.card * hi := by
  calc
    paths.card * lo = ∑ _i ∈ paths, lo := by simp
    _ ≤ ∑ i ∈ paths, scale * (demand i).card := Finset.sum_le_sum lower
    _ = scale * (paths.biUnion demand).card := by
      rw [Finset.card_biUnion indep, Finset.mul_sum]
    _ ≤ scale * (edges.biUnion supply).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card cover)
    _ ≤ scale * ∑ e ∈ edges, (supply e).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ e ∈ edges, scale * (supply e).card := Finset.mul_sum ..
    _ ≤ ∑ _e ∈ edges, hi := Finset.sum_le_sum upper
    _ = edges.card * hi := by simp

/-- Every critical pair uses a route. The set records all its emulator edges,
including those having no endpoint on the corresponding critical path.
Length counts traversals with multiplicity. Each edge has one fixed expansion. -/
structure Routes (paths : Finset P) (edges : Finset E) (C : Type) where
  route : P → Finset E
  critical : P → Finset C
  expand : E → Finset C
  steps : P → ℕ
  len : P → ℕ
  valid : ∀ i ∈ paths, route i ⊆ edges
  disjoint : (paths : Set P).PairwiseDisjoint critical
  size : ∀ i ∈ paths, (critical i).card + 1 = steps i

namespace Routes
variable [DecidableEq E]
variable {paths : Finset P} {edges : Finset E} (R : Routes paths edges C)

def visited (i : P) := (R.route i).biUnion R.expand

def present (i : P) := R.critical i ∩ R.visited i

def used := paths.biUnion R.route

omit [DecidableEq C] in
theorem used_sub : R.used ⊆ edges := by
  intro e he
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp he
  exact R.valid i hi h

omit [DecidableEq E] in
theorem present_disjoint : (paths : Set P).PairwiseDisjoint R.present := by
  intro i hi j hj hij
  exact (R.disjoint hi hj hij).mono Finset.inter_subset_left Finset.inter_subset_left

theorem covered : paths.biUnion R.present ⊆ R.used.biUnion R.expand := by
  intro c hc
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨e, he, hce⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h).2
  exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_biUnion.mpr ⟨i, hi, he⟩, hce⟩

/-- Conditional on the two subdivision and detour estimates from contraction,
the original strict threshold 1/32 suffices. The slack is an integer.
The second estimate uses just one extra step for a missing edge. -/
theorem budget {a r ψ δ : ℕ} (ha : 0 < a) (hr : 8*r ≤ a)
    (hδ : 32*r*δ ≤ a) (hψ : δ < ψ)
    (small : 32 * edges.card < paths.card)
    (stepsLo : ∀ i ∈ paths, a ≤ 4*r*R.steps i)
    (stepsHi : ∀ i ∈ paths, r*R.steps i ≤ 4*a)
    (project : ∀ i ∈ paths, ψ*R.steps i + (R.visited i).card ≤ R.len i)
    (detour : ∀ i ∈ paths,
      ψ*(R.steps i + 1) + R.steps i ≤ R.len i ∨
      ψ*R.steps i + (R.critical i).card + (R.critical i \ R.visited i).card ≤ R.len i) :
    ∃ i ∈ paths, ψ*R.steps i + (R.critical i).card + δ < R.len i := by
  by_contra! short
  have lo : ∀ i ∈ paths, 4*a + 32*r*δ ≤ 32*r*(R.present i).card := by
    intro i hi
    have hs := short i hi
    have hn := R.size i hi
    have he := Finset.card_sdiff_add_card_inter (R.critical i) (R.visited i)
    have hl : R.steps i ≤ (R.present i).card + δ + 1 := by
      unfold present
      rcases detour i hi with h | h
      · rw [Nat.mul_add, Nat.mul_one] at h
        omega
      · omega
    have h := Nat.mul_le_mul_left (32*r) hl
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h
    by_cases hz : δ = 0
    · subst δ
      simp only [Nat.mul_zero, Nat.add_zero] at h ⊢
      linarith only [h, stepsLo i hi, hr]
    · have positive := Nat.le_mul_of_pos_right (32*r) (Nat.pos_of_ne_zero hz)
      linarith only [h, stepsLo i hi, hδ, positive]
  have up : ∀ e ∈ R.used, 32*r*(R.expand e).card ≤ 32*(4*a + 32*r*δ) := by
    intro e he
    obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp he
    have sub : R.expand e ⊆ R.visited i :=
      fun c hc => Finset.mem_biUnion.mpr ⟨e,h,hc⟩
    have hl : (R.expand e).card ≤ R.steps i + δ := by
      have := Finset.card_le_card sub
      have hn := R.size i hi
      have hp := project i hi
      have hs := short i hi
      omega
    have hu := Nat.mul_le_mul_left (32*r) hl
    rw [Nat.mul_add] at hu
    linarith only [hu, stepsHi i hi, Nat.zero_le (r*δ)]
  have h := charge paths R.used R.present R.expand R.present_disjoint R.covered
    (32*r) (4*a + 32*r*δ) (32*(4*a + 32*r*δ)) lo up
  have h' := h.trans (Nat.mul_le_mul_right _ (Finset.card_le_card R.used_sub))
  have hh := Nat.mul_lt_mul_of_pos_right small (show 0 < 4*a + 32*r*δ by omega)
  linarith only [h', hh]

end Routes
end OptimalInner.Expansion
