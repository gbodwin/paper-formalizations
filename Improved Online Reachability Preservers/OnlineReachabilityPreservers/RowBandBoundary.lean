import OnlineReachabilityPreservers.RowBandRange

/-! A failure must persist at exact maxima whose sublists resist
bounded sets of exceptions at almost every occurrence. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RowBand
open Finset Comparison HalfCrossing
local notation "Before" => SourceAudit.BeforeIn
variable {n p k b r C : ℕ} {rows : Family n p}

def Resistant (rows : Family n p) (k b r : ℕ) : Prop :=
  ∀ core : Family n p, (∀ i, (core i).Sublist (rows i)) → Unique core →
    r * (∑ i, (targets core (mass rows/p) k b i).card) < mass rows

def Hard (rows : Family n p) (k b r : ℕ) : Prop :=
  Middle n p k (mass rows) ∧ Resistant rows k b r

def fallback (b r : ℕ) := max (4*(1152*523)) (8*(r*(4*b))^2)

theorem alternative (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (lo : 6 ≤ k) (hi : k ≤ 8) (pos : 0 < mass rows)
    (pb : 0 < b) (r : ℕ) : Flat n p k (mass rows) (fallback b r) ∨ Hard rows k b r := by
  by_cases mid : Middle n p k (mass rows)
  · by_cases bad : Resistant rows k b r
    · exact .inr ⟨mid,bad⟩
    unfold Resistant at bad
    push Not at bad
    obtain ⟨core,inside,one,many⟩ := bad
    have large := mid.1
    exact .inl (((isolate ss inside one pb many).flat ss ok hp (by omega)).weaken (le_max_right ..))
  exact .inl ((tails ss ok hn hp lo hi pos mid).weaken (le_max_left ..))

/-- Test only exact distinct nonempty maximizers in the middle range
that resist every choice of ordered sublists with unique intersections. -/
def Restricted (k b r C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → ∀ rows : Family n p, LiteralHalf k rows →
    HalfMaximum n p k (mass rows) → Hard rows k b r → Flat n p k (mass rows) C

theorem Restricted.literal (test : Restricted k b r C)
    (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b) :
    Literal k (18*(max 2 (max C (fallback b r)) * loss k 1)) := by
  intro n p hn hp feasible
  obtain ⟨M,top,dense,long⟩ := half_exists hp feasible
  obtain ⟨rows,lit,rfl⟩ := top.1
  have two : 2 ≤ k := by omega
  have bound := distinctPathCount_le_square rows lit.1 (fun i => (lit.2.1 i).1)
    (fun i => (lit.2.1 i).2) two lit.2.2
  have flat : Flat n p k (mass rows) (max C (fallback b r)) := by
    rcases alternative (fun i => (lit.2.1 i).2) lit.2.2 hn hp lo hi (hp.trans_le long)
      pb r with easy|hard
    · exact easy.weaken (le_max_right ..)
    exact (test hn hp rows lit top hard).weaken (le_max_left ..)
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,lower,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true)
      two hn hp dense long bound (flat.clean long (hp.trans_le long) lo hi)
  exact ⟨_,top,v,hv,q,hq,out,⟨inj,fun j => ⟨ne j,nd j⟩,ok⟩,lower,upper,caps⟩

theorem literal_iff_restricted (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b) (r : ℕ) :
    (∃ C, Literal k C) ↔ ∃ C, Restricted k b r C := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨max 2 (2*(4*C)),?_⟩
    intro n p hn hp rows lit _ hard
    exact h.test (by omega) rows (fun i => (lit.2.1 i).2) lit.2.2
      (lt_of_le_of_lt (Nat.zero_le _) hard.1.1)
  rintro ⟨C,h⟩
  exact ⟨_,h.literal lo hi pb⟩

theorem indexed_iff_restricted (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b) (r : ℕ) :
    (∃ C, Indexed k C) ↔ ∃ C, Restricted k b r C :=
  (indexed_iff_test lo hi).trans ((literal_iff_test lo hi).symm.trans
    (literal_iff_restricted lo hi pb r))

/-- Each of the three parameters can be fixed as large as desired.
This is conditional on failure and gives no counterexample by itself. -/
theorem obstruction (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b) (r C : ℕ)
    (no : ¬ ∃ L, Literal k L) :
    ∃ n p, 0 < n ∧ 0 < p ∧ ∃ rows : Family n p, LiteralHalf k rows ∧
      HalfMaximum n p k (mass rows) ∧ Hard rows k b r ∧ ¬ Flat n p k (mass rows) C := by
  have bad : ¬ Restricted k b r C := fun h => no ⟨_,h.literal lo hi pb⟩
  unfold Restricted at bad
  push Not at bad
  exact bad

end OnlineReachabilityPreservers.RowBand
