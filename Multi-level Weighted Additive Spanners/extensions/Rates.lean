import Base
namespace MLWAS.Continuous.Original
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {L i j k a b : ℕ} {U : Finset E} {A : ℕ → Finset E}
  {x : E} {ρ : E → ℕ}

/-- Zero outside the bottom set, otherwise the last one-based level. -/
def rank (L : ℕ) (A : ℕ → Finset E) (x : E) :=
  ((range L).filter fun i => x ∈ A i).card

def slice (U : Finset E) (ρ : E → ℕ) (i : ℕ) := U.filter fun e => i < ρ e

theorem rank_le : rank L A x ≤ L := (card_filter_le ..).trans (card_range ..).le

theorem rank_iff (down : ∀ i j, i ≤ j → j < L → A j ⊆ A i) :
    i < rank L A x ↔ i < L ∧ x ∈ A i := by
  constructor
  · intro big
    have lo := big.trans_le rank_le
    refine ⟨lo,?_⟩
    by_contra no
    have sub : ((range L).filter fun j => x ∈ A j) ⊆ range i := by
      intro j hj
      obtain ⟨inside,mem⟩ := mem_filter.mp hj
      exact mem_range.mpr (lt_of_not_ge fun h => no (down i j h (mem_range.mp inside) mem))
    exact big.not_ge ((card_le_card sub).trans (card_range ..).le)
  · rintro ⟨hi,hx⟩
    have sub : range (i+1) ⊆ ((range L).filter fun j => x ∈ A j) := by
      intro j hj
      have le := Nat.le_of_lt_succ (mem_range.mp hj)
      exact mem_filter.mpr ⟨mem_range.mpr (le.trans_lt hi),down _ _ le hi hx⟩
    exact (card_range _).symm.le.trans (card_le_card sub)

theorem recover (inside : ∀ i < L, A i ⊆ U)
    (down : ∀ i j, i ≤ j → j < L → A j ⊆ A i) (hi : i < L) :
    slice U (rank L A) i = A i := by
  ext e
  rw [slice,mem_filter,rank_iff down]
  exact ⟨fun h => h.2.2,fun h => ⟨inside _ hi h,hi,h⟩⟩

theorem rank_slice (bound : ∀ e ∈ U, ρ e ≤ L) (mem : x ∈ U) :
    rank L (slice U ρ) x = ρ x := by
  have eq : ((range L).filter fun i => x ∈ slice U ρ i) = range (ρ x) := by
    ext i
    simp only [mem_filter,mem_range,slice]
    exact ⟨fun h => h.2.2,fun h => ⟨h.trans_le (bound _ mem),mem,h⟩⟩
  rw [rank,eq,card_range]

theorem cost_rates (U : Finset E) (inside : ∀ i < L, A i ⊆ U) :
    cost L A = ∑ e ∈ U, rank L A e := by
  simp only [rank,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have h : (U.filter fun e => e ∈ A i) = A i := by
    ext e
    exact mem_filter.trans ⟨And.right,fun m => ⟨inside i (mem_range.mp hi) m,m⟩⟩
  rw [← sum_filter,h]; simp

theorem slice_cost (bound : ∀ e ∈ U, ρ e ≤ L) :
    cost L (slice U ρ) = ∑ e ∈ U, ρ e := by
  rw [cost_rates (A := slice U ρ) U (fun _ _ => filter_subset ..)]
  exact sum_congr rfl fun _ mem => rank_slice bound mem

def up (a : ℕ) := if a ≤ 1 then a else 2^(Nat.log 2 (a-1)+1)

theorem up_bounds (a : ℕ) : a ≤ up a ∧ up a ≤ 2*a := by
  unfold up
  split
  · omega
  next big =>
    have hi := Nat.pow_log_le_self 2 (show a-1 ≠ 0 by omega)
    have lo := Nat.lt_pow_succ_log_self (show 1<2 by decide) (a-1)
    rw [pow_succ] at lo ⊢
    omega

theorem up_mono : Monotone up := by
  intro a b h
  by_cases ha : a ≤ 1
  · rw [up,ite_eq_left ha]
    exact h.trans (up_bounds b).1
  have hb : ¬b ≤ 1 := by omega
  simp only [up,ite_eq_right ha,ite_eq_right hb]
  exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.log_mono_right (by omega)))

theorem up_exact (k : ℕ) : up (2^k) = 2^k := by
  cases k with
  | zero => rfl
  | succ k =>
    have pos : 0 < 2^k := by positivity
    have le : 2^k ≤ 2^(k+1)-1 := by rw [pow_succ]; omega
    have gt : 1 < 2^(k+1) := by rw [pow_succ]; omega
    have eq := Nat.log_eq_of_pow_le_of_lt_pow le (show 2^(k+1)-1 < 2^(k+1) by omega)
    simp [up,gt.not_ge,eq]

theorem up_threshold : 2^k ≤ up a ↔ first k < a := by
  cases k with
  | zero =>
    have := up_bounds a
    simp only [pow_zero,first]
    omega
  | succ k =>
    rw [first]
    constructor
    · intro high
      by_contra! low
      have := (high.trans (up_mono low)).trans_eq (up_exact _)
      have pos : 0 < 2^k := by positivity
      rw [pow_succ] at this
      omega
    · intro high
      have pos : 0 < 2^k := by positivity
      rw [up,ite_eq_right (by omega)]
      exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ
        (Nat.le_log_of_pow_le (by decide) (by omega)))

end
end MLWAS.Continuous.Original
