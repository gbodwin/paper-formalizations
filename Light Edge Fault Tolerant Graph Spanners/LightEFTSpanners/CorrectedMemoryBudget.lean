import LightEFTSpanners.CorrectedPackingSize
import Mathlib.Data.Nat.Log

/-! Global word sizing after seed and forest production. Use a fresh
arena with room for the input, source, and sixteen fresh words per
charged slot, even if nothing is reclaimed. Ghost charge counters do
not consume program memory. -/
namespace LightEFTSpanners.Raw.Binary
open Fair Hosts StoredForestHosts
variable {n b q : ℕ}

def arena (n m s : ℕ) :=
  16*(64+n+m+s+n*n+(128*(s+1+5)*n+1)+bitBound n m s+totalSlots n m s m)

def capacity (n m b s : ℕ) :=
  b + ((arena n m s).log2+1) + Fair.width n n s (slotBound n s m (n*n)) + 2

theorem capacity_ge (n m b s : ℕ) : b ≤ capacity n m b s := by
  unfold capacity
  omega

theorem capacity_bound (n m b s : ℕ) :
    capacity n m b s ≤ b+(arena n m s+1)+(slotBound n s m (n*n)+n+n*(s+1)+1)+2 := by
  unfold capacity
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (Nat.succ_le_succ (Nat.log2_le_self _)) _)
    (Fair.width_bound _ _ _ _)) _

theorem address_bound (n m b s : ℕ) :
    arena n m s < 2^capacity n m b s :=
  (Nat.lt_log2_self (n:=arena n m s)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold capacity; omega))

theorem counters (n m b s : ℕ) :
    let W := capacity n m b s
    n < 2^W ∧ m < 2^W ∧ s+1 < 2^W ∧ n*n < 2^W ∧
    8*reps n (s+1) < 2^W ∧ bitBound n m s < 2^W ∧ 16*totalSlots n m s m < 2^W := by
  have h := address_bound n m b s
  unfold arena at h
  simp only [reps_eq]
  omega

theorem raise_input {xs : List (Row n)} (he : Encoded xs b) (s : ℕ) :
    Encoded xs (capacity n xs.length b s) := by
  have h := capacity_ge n xs.length b s
  refine ⟨he.1.trans_le h,fun r hr => ?_⟩
  obtain ⟨hid,hw⟩ := he.2 r hr
  exact ⟨hid.trans_le (Nat.pow_le_pow_right (by decide) h),hw.widen h⟩

theorem tape_capacity (xs : List (Row n)) (z : SeedData n) (es : Forests n (q+1))
    (b f s : ℕ) (hq : q+1 ≤ n) (hf : f ≤ n) :
    let _ := finiteIndex es
    let w := wordWidth n f s (Index es) (order xs z).length
    let B := capacity n xs.length b s
    w+1 ≤ B ∧ 2^w < 2^B := by
  let _ := finiteIndex es
  have he : Fintype.card (Key n) ≤ n^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
      Fintype.card_le_of_surjective Sym2.mk.uncurry (Sym2.mk_surjective (α:=Fin n))
  have hj : Fintype.card (Index es) ≤ n*n := by
    have hi : Fintype.card (Index es) = (indices es).length := by
      change (indices es : Multiset (Index es)).card = _
      exact Multiset.coe_card _
    exact hi.le.trans ((indices_length es).trans (Nat.mul_le_mul_right _ hq))
  have hd : cells (Fin n) (Index es) (reps n (s+1)) (order xs z).length ≤
      slotBound n s xs.length (n*n) := by
    rw [cells,reps_eq,slotBound]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ he) hj) (run_size xs z).1
  have hw : wordWidth n f s (Index es) (order xs z).length ≤
      Fair.width n n s (slotBound n s xs.length (n*n)) := by
    simp only [wordWidth,Fair.width_eq,Nat.log2_eq_log_two]
    exact Nat.succ_le_succ (Nat.log_mono_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hf)))
  dsimp only
  have hw' := hw.trans_lt (show Fair.width n n s (slotBound n s xs.length (n*n)) <
      capacity n xs.length b s by unfold capacity; omega)
  exact ⟨hw',Nat.pow_lt_pow_right (by decide) hw'⟩

end LightEFTSpanners.Raw.Binary
