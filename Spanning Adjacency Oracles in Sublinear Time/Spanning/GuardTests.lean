import Spanning.MatrixCount
import Spanning.Resample
import Spanning.ScreenTrace
import Spanning.Tail

/-! PDF p. 14. Screen a local answer set on a common tape of
independent uniform incident slots. Union two independently selected
candidates after screening. Count failures for the whole graph. -/
namespace Spanning.Lower.Guard
open Finset
variable {E : Type} [DecidableEq E] [Fintype E] {L d b p K : ℕ}

def screen (A : Finset E) (w : Fin L → E) :=
  if ∀ i, w i ∉ A then A else ∅

def M (E : Type) [Fintype E] (L : ℕ) := Fintype.card E ^ L

def spill (A : Finset E) (d : ℕ) (w : Fin (d*5) → E) :=
  if Fintype.card E < d*(screen A w).card then 1 else 0

theorem spill_bound (A : Finset E) (dp : 0 < d) :
    32*(∑ w, spill A d w) ≤ M E (d*5) := by
  have eq : tapes (univ : Finset E) (d*5) = univ := by
    ext w; simp [tapes]
  by_cases a : Fintype.card E < d*A.card
  · have h := uniform_miss_bound (subset_univ A) dp
      ((card_le_univ _).trans a.le) 5
    have g := tapes_card (univ : Finset E) (d*5)
    rw [eq,card_univ (α := E)] at g
    rw [misses,eq,g] at h
    apply le_trans _ h
    apply Nat.mul_le_mul_left
    unfold spill
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    apply card_le_card
    intro w hw
    obtain ⟨m,large⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨m,?_⟩
    by_contra no
    simp [screen,no] at large
  · have zero (w : Fin (d*5) → E) : spill A d w = 0 := by
      unfold spill
      apply ite_eq_right
      unfold screen
      split
      · exact a
      · simp
    simp [zero]

theorem power_loss {m s : ℕ} (sub : s ≤ m) (L : ℕ) :
    m*(m^L-(m-s)^L) ≤ L*s*m^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have a := Nat.pow_le_pow_left (Nat.sub_le m s) L
    have b : (m-s)^(L+1) + (m-s)^L*s = (m-s)^L*m := by
      rw [pow_succ,← Nat.mul_add,Nat.sub_add_cancel sub]
    have c : m^(L+1)-(m-s)^(L+1) = (m^L-(m-s)^L)*m + (m-s)^L*s := by
      rw [pow_succ m,Nat.sub_mul]
      have z := Nat.mul_le_mul_right m a
      omega
    rw [c,Nat.mul_add,← Nat.mul_assoc]
    apply (Nat.add_le_add (Nat.mul_le_mul_right m ih)
      (Nat.mul_le_mul_left m (Nat.mul_le_mul_right s a))).trans
    exact le_of_eq (by ring)

def discarded (A : Finset E) (w : Fin L → E) : ℕ :=
  if ∀ i, w i ∉ A then 0 else 1

theorem discard_bound (A : Finset E) (L : ℕ) :
    Fintype.card E*(∑ w : Fin L → E, discarded A w) ≤ L*A.card*M E L := by
  have eq : tapes (univ : Finset E) L = univ := by
    ext w; simp [tapes]
  have a := count_misses univ A L
  rw [misses,eq,card_sdiff_of_subset (subset_univ A),card_univ] at a
  have c := tapes_card (univ : Finset E) L
  rw [eq,card_univ (α := E)] at c
  have z : (∑ w : Fin L → E, discarded A w) =
      Fintype.card E^L - (Fintype.card E-A.card)^L := by
    let P := fun w : Fin L → E => ∀ i, w i ∉ A
    have e : (∑ w : Fin L → E, discarded A w) = (univ.filter fun w => ¬P w).card := by
      rw [Spanning.Lower.filter_sum]
      apply sum_congr rfl
      intro w _
      simp only [discarded,P,ite_not]
    rw [e]
    have h := card_filter_add_card_filter_not (s := univ) P
    unfold P at *
    omega
  rw [z]
  exact power_loss (card_le_univ A) L

def trouble (A : Fin b → Finset E) (excluded : Finset (Fin b)) (d : ℕ)
    (j : Fin b) (w : Fin (d*5) → E) :=
  (if j ∈ excluded then 1 else 0) + discarded (A j) w

theorem trouble_bound (A : Fin b → Finset E) (excluded : Finset (Fin b))
    (mp : 0 < Fintype.card E) (small : ∑ j, (A j).card ≤ K)
    (few : excluded.card ≤ p)
    (budget : 32*(p*Fintype.card E+d*5*K) ≤ b*Fintype.card E) :
    32*(∑ j, ∑ w, trouble A excluded d j w) ≤ b*M E (d*5) := by
  have c := tapes_card (univ : Finset E) (d*5)
  have eq : tapes (univ : Finset E) (d*5) = univ := by
    ext w; simp [tapes]
  rw [eq,card_univ (α := E)] at c
  have a := sum_le_sum (s := (univ : Finset (Fin b))) fun j _ => discard_bound (A j) (d*5)
  rw [← mul_sum,← sum_mul,← mul_sum] at a
  have u : (∑ j, ∑ _w : Fin (d*5) → E, if j ∈ excluded then 1 else (0:ℕ)) =
      M E (d*5)*excluded.card := by
    rw [sum_comm,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,c,M]
  unfold trouble
  simp only [sum_add_distrib]
  rw [u]
  apply Nat.le_of_mul_le_mul_left _ mp
  linarith only [a,Nat.mul_le_mul_right (M E (d*5)) budget,
    Nat.mul_le_mul_right (Fintype.card E*M E (d*5)) few,
    Nat.mul_le_mul_right (d*5*M E (d*5)) small]

end Spanning.Lower.Guard
