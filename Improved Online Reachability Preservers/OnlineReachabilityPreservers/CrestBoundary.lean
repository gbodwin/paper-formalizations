import OnlineReachabilityPreservers.CrestCleaning

/-! A fixed choice of the exclusion parameters restricts the unresolved
output-average question at exact half-free maxima. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset Comparison RowBand
variable {k b r h m C : ℕ}

def Remaining (k b r h m C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → ∀ rows : Family n p, LiteralHalf k rows →
    HalfMaximum n p k (mass rows) → Hard rows k b r → Cove.Persistent rows k b r →
    Persistent rows k r h m → Flat n p k (mass rows) C

theorem Remaining.restrict (test : Remaining k b r h m C) (lo : 6 ≤ k) (ph : 0 < h) :
    Cove.Remaining k b r (max C (fee (budget r h m))) := by
  intro n p hn hp rows lit top hard bands
  by_cases survives : Persistent rows k r h m
  · exact (test hn hp rows lit top hard bands survives).weaken (le_max_left ..)
  have big := hard.1.1
  exact (reduce (fun i => (lit.2.1 i).2) lit.2.2 lo hp (by omega)
    (Or.inl ⟨r,h,m,ph,rfl,survives⟩)).weaken (le_max_right ..)

theorem literal_iff (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b) (ph : 0 < h) (r m : ℕ) :
    (∃ C, Literal k C) ↔ ∃ C, Remaining k b r h m C := by
  rw [Cove.literal_iff lo hi pb r]
  constructor
  · rintro ⟨C,t⟩
    exact ⟨C,fun _ _ hn hp rows lit top hard bands _ => t hn hp rows lit top hard bands⟩
  rintro ⟨C,t⟩
  exact ⟨_,t.restrict lo ph⟩

theorem indexed_iff (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b) (ph : 0 < h) (r m : ℕ) :
    (∃ C, Indexed k C) ↔ ∃ C, Remaining k b r h m C :=
  (indexed_iff_test lo hi).trans ((literal_iff_test lo hi).symm.trans (literal_iff lo hi pb ph r m))

theorem obstruction (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b) (ph : 0 < h) (r m C : ℕ)
    (no : ¬ ∃ L, Literal k L) :
    ∃ n p, 0 < n ∧ 0 < p ∧ ∃ rows : Family n p, LiteralHalf k rows ∧
      HalfMaximum n p k (mass rows) ∧ Hard rows k b r ∧ Cove.Persistent rows k b r ∧
      Persistent rows k r h m ∧ ¬ Flat n p k (mass rows) C := by
  have bad : ¬ Remaining k b r h m C := fun t => no ((literal_iff lo hi pb ph r m).mpr ⟨C,t⟩)
  unfold Remaining at bad
  push Not at bad
  exact bad

end OnlineReachabilityPreservers.Crest
