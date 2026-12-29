import PathDiscrepancy.Cycles

/-! A secondary symmetric price separates all simple words with the same
start. Scale the original prices before adding it, so that every strict
comparison on simple paths survives. Works also for asymmetric graphs. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w d : V → V → R}

structure Resolves (a : V → V → Prop) (w d : V → V → R) : Prop where
  cycles : StrictCycles a d
  weak : NoNegative a d
  sym : (∀ x y, w x y = w y x) → ∀ x y, d x y = d y x
  strict : ∀ p q : List V, p.Nodup → q.Nodup → cost w p < cost w q → cost d p < cost d q
  apart : ∀ p q : List V, distinctPaths p q → cost d p ≠ cost d q

theorem positive_total {z : V → V → R} (pos : ∀ x y, 0 < z x y) (p : List V) :
    0 ≤ cost z p ∧ (1 < p.length → 0 < cost z p) := by
  induction p using List.twoStepInduction with
  | nil => simp [cost]
  | singleton => simp [cost]
  | cons_cons x y b _ ih =>
    have h := add_pos_of_pos_of_nonneg (pos x y) (ih y).1
    exact ⟨h.le,fun _ => h⟩

variable [Fintype V]

theorem resolve (nn : NoNegative a w) : ∃ d, Resolves a w d := by
  classical
  let W := words V (Fintype.card V)
  have mem : ∀ p : List V, p.Nodup → p ∈ W := fun p h => words_mem p _ (length_bound h)
  obtain ⟨z,hz,diff⟩ := refine_many (a := fun _ _ => True) (w := fun _ _ => (1:R))
    (fun _ _ _ => zero_lt_one) (fun _ _ => rfl) (W ×ˢ W)
  obtain ⟨c,hc,gap⟩ := above_all (W ×ˢ W)
    (fun e => (cost z e.1 - cost z e.2) / (cost w e.2 - cost w e.1))
  let d := fun x y => c * w x y + z x y
  have formula : ∀ p, cost d p = c * cost w p + cost z p := by
    intro p
    unfold d
    rw [cost_add,cost_scale]
  have aux := positive_total (z := z) (fun x y => hz.pos x y trivial)
  have keep : ∀ p q : List V, p.Nodup → q.Nodup → cost w p < cost w q → cost d p < cost d q := by
    intro p q np nq lt
    have b := gap (p,q) (mem_product.mpr ⟨mem p np,mem q nq⟩)
    have b' := (div_lt_iff₀ (sub_pos.mpr lt)).mp b
    rw [formula,formula]
    linarith
  refine ⟨d,?_,?_,?_,keep,?_⟩
  · intro x p hp len
    rw [formula]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (nn _ _ hp)) ((aux p).2 len)
  · intro x p hp
    rw [formula]
    exact add_nonneg (mul_nonneg hc.le (nn _ _ hp)) (aux p).1
  · intro sym x y
    simp only [d,sym x y,hz.sym x y]
  intro p q h
  rcases lt_trichotomy (cost w p) (cost w q) with lt|eq|gt
  · exact (keep p q h.1 h.2.1 lt).ne
  · rw [formula,formula,eq]
    exact fun e => diff (p,q) (mem_product.mpr ⟨mem p h.1,mem q h.2.1⟩) h (add_left_cancel e)
  exact (keep q p h.2.1 h.1 gt).ne'

end PathDiscrepancy.Ordered
