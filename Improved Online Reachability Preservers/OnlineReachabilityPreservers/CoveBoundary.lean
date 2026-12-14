import OnlineReachabilityPreservers.CoveCleaning

/-! A remaining question at exact maxima. The fan test is simultaneous
over all sublists, including sublists with repeated intersections. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cove
open Finset Detour HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M k b h r : ℕ} {rows src sel : Family n p}
variable {C : ℕ}

def Remaining (k b r C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → ∀ rows : Family n p, LiteralHalf k rows →
    HalfMaximum n p k (mass rows) → Hard rows k b r → Persistent rows k b r →
    Flat n p k (mass rows) C

theorem Remaining.restrict (test : Remaining k b r C) (lo : 6 ≤ k) (pb : 0 < b) :
    Restricted k b r (max C (fee k b r)) := by
  intro n p hn hp rows lit top hard
  by_cases persists : Persistent rows k b r
  · exact (test hn hp rows lit top hard persists).weaken (le_max_left ..)
  have big := hard.1.1
  have long : p ≤ mass rows := by omega
  exact (reduce (fun i => (lit.2.1 i).2) lit.2.2 lo hp long pb persists).weaken (le_max_right ..)

theorem literal_iff (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b) (r : ℕ) :
    (∃ C, Literal k C) ↔ ∃ C, Remaining k b r C := by
  rw [literal_iff_restricted lo hi pb r]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun _ _ hn hp rows lit top hard _ => h hn hp rows lit top hard⟩
  rintro ⟨C,h⟩
  exact ⟨_,h.restrict lo pb⟩

theorem indexed_iff (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b) (r : ℕ) :
    (∃ C, Indexed k C) ↔ ∃ C, Remaining k b r C :=
  (indexed_iff_test lo hi).trans ((literal_iff_test lo hi).symm.trans (literal_iff lo hi pb r))

theorem obstruction (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b) (r C : ℕ)
    (no : ¬ ∃ L, Literal k L) :
    ∃ n p, 0 < n ∧ 0 < p ∧ ∃ rows : Family n p, LiteralHalf k rows ∧
      HalfMaximum n p k (mass rows) ∧ Hard rows k b r ∧ Persistent rows k b r ∧
      ¬ Flat n p k (mass rows) C := by
  have bad : ¬ Remaining k b r C := fun h => no ((literal_iff lo hi pb r).mpr ⟨C,h⟩)
  unfold Remaining at bad
  push Not at bad
  exact bad

end OnlineReachabilityPreservers.Cove
