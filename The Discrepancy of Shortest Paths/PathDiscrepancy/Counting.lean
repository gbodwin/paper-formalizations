import PathDiscrepancy.Privacy
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic

/-! The reconstruction argument used for the corrected Lemma 9.5.
Only the postprocessed output (a binary vector) is finite. -/
namespace PathDiscrepancy.Reconstruction
open Finset
variable {V R : Type*} [Fintype V] [DecidableEq V]
abbrev Word (V : Type*) := V → Bool

def flip (i : V) (x : Word V) : Word V := fun j => if j = i then !(x j) else x j

omit [Fintype V] in
@[simp] theorem flip_twice (i : V) (x : Word V) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

def involution (i : V) : Word V ≃ Word V :=
  ⟨flip i, flip i, flip_twice i, flip_twice i⟩

def wrong (x y : Word V) := deltaSet univ x y

def tests (m : ℕ) (x : Word V) (i : V) : Finset (Word V) :=
  univ.filter fun y => (wrong x y).card ≤ m ∧ x i = y i

@[simp] theorem tests_iff (m : ℕ) (x y : Word V) (i : V) :
    y ∈ tests m x i ↔ (wrong x y).card ≤ m ∧ x i = y i := by simp [tests]

theorem direct_count (m : ℕ) (x y : Word V) (h : (wrong x y).card ≤ m) :
    Fintype.card V ≤ (univ.filter fun i => y ∈ tests m x i).card + m := by
  have e : univ.filter (fun i => y ∈ tests m x i) = univ \ wrong x y := by
    ext i
    simp only [mem_filter,tests_iff,h,true_and,mem_sdiff]
    simp [wrong,deltaSet]
  rw [e, card_sdiff_of_subset (subset_univ _),card_univ]
  omega

theorem reverse_count (m : ℕ) (x y : Word V) :
    (univ.filter fun i => y ∈ tests m (flip i x) i).card ≤ m+1 := by
  let A := univ.filter fun i => y ∈ tests m (flip i x) i
  by_cases empty : A = ∅
  · change A.card ≤ _
    simp [empty]
  have ha : A ⊆ wrong x y := by
    intro i hi
    have eq := ((tests_iff _ _ _ _).mp (mem_filter.mp hi).2).2
    simp only [flip, ↓reduceIte] at eq
    simp [wrong,deltaSet,← eq]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
  have h := ((tests_iff _ _ _ _).mp (mem_filter.mp hi).2).1
  have sub : wrong x y ⊆ insert i (wrong (flip i x) y) := by
    intro j hj
    by_cases e : j = i
    · simp [e]
    · have hne : x j ≠ y j := (mem_filter.mp hj).2
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, by simpa [flip,e] using hne⟩))
  exact (card_le_card (ha.trans sub)).trans ((card_insert_le _ _).trans (Nat.add_le_add_right h _))

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def mass (μ : Word V → Word V → R) (x : Word V) (A : Finset (Word V)) :=
  ∑ y ∈ A, μ x y

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem count_mass (μ : Word V → Word V → R) (x : Word V) (T : V → Finset (Word V)) :
    ∑ i, mass μ x (T i) =
      ∑ y, ((univ.filter fun i => y ∈ T i).card : R) * μ x y := by
  classical
  have e : ∀ i, mass μ x (T i) = ∑ y, if y ∈ T i then μ x y else 0 := by
    intro i
    rw [← sum_filter]
    simp [mass]
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← sum_filter]; simp [nsmul_eq_mul]

/-- No private decoder has high recovery probability at every input in the
indicated numerical regime. The test uses just one-bit neighbors and finite events. -/
theorem no_decoder (μ : Word V → Word V → R) (m : ℕ) (a δ s : R)
    (nonneg : ∀ x y, 0 ≤ μ x y) (norm : ∀ x, ∑ y, μ x y = 1) (ha : 0 ≤ a)
    (dp : ∀ x i A, mass μ x A ≤ a * mass μ (flip i x) A + δ)
    (ok : ∀ x, s ≤ mass μ x (univ.filter fun y => (wrong x y).card ≤ m))
    (hm : m ≤ Fintype.card V)
    (lim : a * ((m : R)+1) + (Fintype.card V : R)*δ <
      ((Fintype.card V : R)-m)*s) : False := by
  classical
  let n : R := Fintype.card V
  have diff : 0 ≤ n - m := sub_nonneg.mpr (Nat.cast_le.mpr hm)
  have lower : ∀ x, (n-m)*s ≤ ∑ i, mass μ x (tests m x i) := by
    intro x
    apply (mul_le_mul_of_nonneg_left (ok x) diff).trans
    rw [count_mass, mass, mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun y => (wrong x y).card ≤ m) univ)
      (fun y _ _ => mul_nonneg (Nat.cast_nonneg _) (nonneg x y)))
    refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (nonneg x y)
    apply sub_le_iff_le_add.mpr
    have g := direct_count m x y (mem_filter.mp hy).2
    simpa [n] using (Nat.cast_le (α := R)).mpr g
  have upper : ∀ x, (∑ i, mass μ x (tests m (flip i x) i)) ≤ (m : R)+1 := by
    intro x
    rw [count_mass]
    calc
      _ ≤ ∑ y, ((m : R)+1)*μ x y := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (nonneg x y)
        simpa using (Nat.cast_le (α := R)).mpr (reverse_count m x y)
      _ = _ := by rw [← mul_sum, norm, mul_one]
  have reindex : (∑ x, ∑ i, mass μ (flip i x) (tests m x i)) =
      ∑ x, ∑ i, mass μ x (tests m (flip i x) i) := by
    rw [sum_comm, sum_comm (f := fun x i => mass μ x (tests m (flip i x) i))]
    refine sum_congr rfl fun i _ => Fintype.sum_equiv (involution i) _ _ ?_
    intro x
    change mass μ (flip i x) _ = mass μ (flip i x) (tests m (flip i (flip i x)) i)
    rw [flip_twice]
  have total : (∑ _x : Word V, (n-m)*s) ≤
      ∑ _x : Word V, (a*((m : R)+1) + n*δ) := by
    apply (sum_le_sum (fun x _ => lower x)).trans
    apply (sum_le_sum (fun x _ => sum_le_sum (fun i _ => dp x i (tests m x i)))).trans
    simp only [sum_add_distrib, ← mul_sum, reindex]
    apply add_le_add
    · rw [← sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => upper x)) ha
    · simp [n,nsmul_eq_mul,mul_left_comm]
  exact (sum_lt_sum_of_nonempty univ_nonempty (fun (_ : Word V) _ => lim)).not_ge total

end PathDiscrepancy.Reconstruction
