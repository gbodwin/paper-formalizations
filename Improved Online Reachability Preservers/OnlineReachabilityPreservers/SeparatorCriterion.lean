import OnlineReachabilityPreservers.SeparatorCut

/-! Reduce the comparison to dense half maximizers that expand at
every cut. This gives a necessary condition for failure, with a
converse only for obstructions at arbitrarily large scales. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C B : ℕ}

/-- A single maximizing family meets both the smaller-budget tests and
the incidence cut inequalities. -/
def ExpandingFailure (k C : ℕ) : Prop :=
  ∃ n p B, 0 < n ∧ 0 < p ∧ FullMaximum n p k B ∧
    C*p < n*n-n ∧ C*n < p*p-p ∧
    ∃ rows : Family n p, LiteralHalf k rows ∧
      (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) k →
        mass other ≤ mass rows) ∧
      (C+3)*(B+n+p) < mass rows ∧
      (∀ i, C+3 < (rows i).length) ∧
      (∀ x, C+3 < (occurrences (fun i => (rows i).toFinset) x).card) ∧
      Expansion (C+3) rows ∧ StrictDrop n p k (C+3) (mass rows) ∧
      ExpansionAt (C+3) rows

theorem expanding_of_failure (three : 3 ≤ k) (no : ¬ Ratio k (10*(C+3))) :
    ExpandingFailure k C := by
  obtain ⟨n,p,B,hn,hp,rows,ss,legal,top,h⟩ := minimizing no
  have two : 2 ≤ k := by omega
  have high : (C+3)*(n+p) < mass rows :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h.high
  have grow := h.drop.expansion ss legal high
  have long := grow.length ss
  have inj := nontrivial_halfFree_paths_injective ss (fun i => by have := long i; omega) two legal
  have outside : ¬ (n*n-n ≤ C*p ∨ p*p-p ≤ C*n) := by
    intro small
    have budget := unbalancedBridgeBudgets_of_bounded_pair_ratios (cutoff := k)
      (small.imp_right (fun h => ⟨three,h⟩))
    have low := halfBridgeFree_mass_le_of_unbalanced_budgets rows ss legal two hn hp
      (by omega) budget
    exact high.not_ge (low.trans (Nat.mul_le_mul_left _ (by omega)))
  exact ⟨n,p,B,hn,hp,h.full,lt_of_not_ge (fun e => outside (.inl e)),
    lt_of_not_ge (fun e => outside (.inr e)),rows,
    ⟨inj,fun i => ⟨List.length_pos_iff.mp (by have := long i; omega),ss i⟩,legal⟩,
    top,h.high,long,grow.degree ss,grow,h.drop,h.cut ss legal⟩

theorem ExpandingFailure.obstruction (h : ExpandingFailure k C) : Obstruction k C := by
  obtain ⟨n,p,B,hn,hp,top,v,q,rows,ok,best,high,l,d,g,drop,_⟩ := h
  exact ⟨n,p,B,hn,hp,top,v,q,rows,ok,best,high,l,d,g,drop⟩

theorem failure_iff_expanding (three : 3 ≤ k) :
    (¬ ∃ C, Printed k C) ↔ ∀ C, ExpandingFailure k C := by
  constructor
  · rw [printed_iff_ratio (by omega : 2 ≤ k)]
    exact fun no _ => expanding_of_failure three (fun h => no ⟨_,h⟩)
  exact fun family => (failure_iff_obstructions three).2 (fun a => (family a).obstruction)

theorem printed_of_no_expanding (three : 3 ≤ k) (missing : ¬ ExpandingFailure k C) :
    Printed k ((10*(C+3)+1)*(18*fullFixedCutoffLoss k)) := by
  have ratio : Ratio k (10*(C+3)) := by
    by_contra no
    exact missing (expanding_of_failure three no)
  exact ratio.printed (by omega)

end OnlineReachabilityPreservers.Comparison.Separator
