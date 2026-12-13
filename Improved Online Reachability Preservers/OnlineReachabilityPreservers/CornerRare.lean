import OnlineReachabilityPreservers.CornerCleaning

/-! At half cutoffs six through eight the adaptive requests can all
be answered on very few paths if output-average cleaning fails. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Corner
open Finset
variable {n p k j t : ℕ} {rows : Family n p}

def Sparse (rows : Family n p) (k j t : ℕ) : Prop :=
  ∃ part : Family n p, (∀ i, (part i).Sublist (rows i)) ∧
    t*((pieceIncidences part univ).image Prod.fst).card ≤ p ∧
    ∃ A ⊆ pieceIncidences part univ,
      t*mass rows < t*A.card + mass rows ∧ Play part k j A ∅ ∅

def allowance (k j t : ℕ) := max ((2*t)*RowBand.loss k ((2*t)*(2*t)))
    (charge k j (2*t) * fullFixedCutoffLoss k)

theorem raise_loss {M C D : ℕ} (good : RowBand.Clean n p k M C) (le : C ≤ D) :
    RowBand.Clean n p k M D := by
  obtain ⟨v,hv,q,hq,out,ss,ok,lower,upper,caps⟩ := good
  exact ⟨v,hv,q,hq,out,ss,ok,lower.trans (Nat.mul_le_mul_right _ le),upper,caps⟩

theorem rare (hn : 0 < n) (hp : 0 < p) (lo : 6 ≤ k) (hi : k ≤ 8)
    (ss : ∀ i, (rows i).Nodup) (ok : localOrderAdmissible true k rows)
    (top : Profile.Bound true k n p (mass rows))
    (bad : ¬ RowBand.Clean n p k (mass rows) (allowance k j t)) :
    Sparse rows k j t := by
  obtain ⟨B,full,_,_⟩ := full_exists hn hp k
  have gap : charge k j (2*t) * B < mass rows :=
    small_full hn hp top full fun good => bad (raise_loss good (le_max_right ..))
  have pos : 0 < mass rows := Nat.zero_lt_of_lt gap
  rcases Profile.rows_or_clean rows ss ok pos lo hi (2*t) with h | other
  · exact (bad (raise_loss h (le_max_left ..))).elim
  obtain ⟨S,sub,few,high⟩ := other
  obtain ⟨part,little,eq,A,inside,large,play⟩ := restricted ss full sub j
  refine ⟨part,little,?_,A,by rw [eq];exact inside,?_,play⟩
  · rw [eq]
    exact (Nat.mul_le_mul_right _ (show t ≤ 2*t by omega)).trans few
  · change 2*t*mass rows ≤ 2*t*S.card + mass rows at high
    have lower := Nat.mul_le_mul_left (2*t) large
    unfold charge at gap
    rw [mul_add] at lower
    simp only [← mul_assoc] at lower high gap
    linarith only [lower,high,gap]

/-- The unrestricted indexed claim reduces to a fixed depth and a
fixed fraction. All budgets remain quantified in the restricted test. -/
def SparseTest (k j t C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → ∀ rows : Family n p, (∀ i, (rows i).Nodup) →
    localOrderAdmissible true k rows → Profile.Bound true k n p (mass rows) →
    Sparse rows k j t → RowBand.Clean n p k (mass rows) C

theorem indexed_iff (lo : 6 ≤ k) (hi : k ≤ 8) (j t : ℕ) :
    (∃ C, RowBand.Indexed k C) ↔ ∃ C, SparseTest k j t C := by
  constructor
  · rintro ⟨C,all⟩
    refine ⟨C,?_⟩
    intro n p hn hp rows ss ok top _
    obtain ⟨best,nd,legal,bound,clean⟩ := all hn hp
    have eq : mass best = mass rows := le_antisymm (top best nd legal) (bound rows ss ok)
    rw [eq] at clean
    exact clean
  · rintro ⟨C,test⟩
    refine ⟨max C (allowance k j t),?_⟩
    intro n p hn hp
    obtain ⟨paths,ss,ok,top,_,_⟩ := localOrderExtremal_isDense n p k true hn hp
    refine ⟨paths,ss,ok,top,?_⟩
    by_cases good : RowBand.Clean n p k (mass paths) (allowance k j t)
    · exact raise_loss good (le_max_right ..)
    exact raise_loss (test hn hp paths ss ok top (rare hn hp lo hi ss ok top good)) (le_max_left ..)

theorem literal_iff (lo : 6 ≤ k) (hi : k ≤ 8) (j t : ℕ) :
    (∃ C, RowBand.Literal k C) ↔ ∃ C, SparseTest k j t C :=
  (RowBand.literal_iff_test lo hi).trans ((RowBand.indexed_iff_test lo hi).symm.trans
    (indexed_iff lo hi j t))

end OnlineReachabilityPreservers.Comparison.Corner
