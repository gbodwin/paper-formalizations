import OnlineReachabilityPreservers.ComparisonSupport

/-! A failure of the printed comparison would already appear on
maximizers with strict loss on all smaller occupied supports. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C B : ℕ}

/-- A potential obstruction at scale C. Its half maximizer is
simultaneously optimal under the indexed and distinct conventions. -/
def Obstruction (k C : ℕ) : Prop :=
  ∃ n p B, 0 < n ∧ 0 < p ∧ FullMaximum n p k B ∧
    C*p < n*n-n ∧ C*n < p*p-p ∧
    ∃ rows : Family n p, LiteralHalf k rows ∧
      (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) k →
        mass other ≤ mass rows) ∧
      (C+3)*(B+n+p) < mass rows ∧
      (∀ i, C+3 < (rows i).length) ∧
      (∀ x, C+3 < (occurrences (fun i => (rows i).toFinset) x).card) ∧
      Expansion (C+3) rows ∧ StrictDrop n p k (C+3) (mass rows)

theorem obstruction_of_failure (three : 3 ≤ k) (no : ¬ Ratio k (3*(C+3))) :
    Obstruction k C := by
  obtain ⟨n,p,B,hn,hp,full,rows,ss,legal,top,bad,drop⟩ := extremal_failure no
  have two : 2 ≤ k := by omega
  have high : (C+3)*(n+p) < mass rows :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) bad
  have grow := drop.expansion ss legal high
  have long := grow.length ss
  have inj := nontrivial_halfFree_paths_injective ss (fun i => by have := long i; omega) two legal
  have outside : ¬ (n*n-n ≤ C*p ∨ p*p-p ≤ C*n) := by
    intro small
    have budget := unbalancedBridgeBudgets_of_bounded_pair_ratios (cutoff := k)
      (small.imp_right (fun h => ⟨three,h⟩))
    have low := halfBridgeFree_mass_le_of_unbalanced_budgets rows ss legal two hn hp
      (by omega) budget
    exact high.not_ge (low.trans (Nat.mul_le_mul_left _ (by omega)))
  exact ⟨n,p,B,hn,hp,full,lt_of_not_ge (fun e => outside (.inl e)),
    lt_of_not_ge (fun e => outside (.inr e)),rows,
    ⟨inj,fun i => ⟨List.length_pos_iff.mp (by have := long i; omega),ss i⟩,legal⟩,
    top,bad,long,grow.degree ss,grow,drop⟩

theorem Obstruction.excludes (bad : Obstruction k C) : ¬ Ratio k C := by
  obtain ⟨n,p,B,hn,hp,full,_,_,rows,ok,_,high,_⟩ := bad
  intro ratio
  have bound := ratio hn hp full rows (fun i => (ok.2.1 i).2) ok.2.2
  exact high.not_ge (bound.trans (Nat.mul_le_mul (by omega) (by omega)))

/-- The quantifier over C is essential. A single obstruction need not
refute the assertion with a larger loss. -/
theorem failure_iff_obstructions (three : 3 ≤ k) :
    (¬ ∃ C, Printed k C) ↔ ∀ C, Obstruction k C := by
  rw [printed_iff_ratio (by omega : 2 ≤ k)]
  exact ⟨fun no _ => obstruction_of_failure three (fun h => no ⟨_,h⟩),
    fun family ⟨C,ratio⟩ => (family C).excludes ratio⟩

theorem printed_of_no_obstruction (three : 3 ≤ k) (missing : ¬ Obstruction k C) :
    Printed k ((3*(C+3)+1)*(18*fullFixedCutoffLoss k)) := by
  have ratio : Ratio k (3*(C+3)) := by
    by_contra no
    exact missing (obstruction_of_failure three no)
  exact ratio.printed (by omega)

end OnlineReachabilityPreservers.Comparison
