import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace VFTEmulators
open Finset

/-- Clearing denominators in the elementary Bernoulli inequality. -/
theorem block_aux (m t b : ℕ) :
    (m+b*t)*m^b ≤ (m+t)^b*m := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      _ ≤ (m+b*t)*m^b*(m+t) := by
        rw [pow_succ]
        nlinarith only [Nat.zero_le (b*t*t*m^b)]
      _ ≤ (m+t)^b*m*(m+t) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem block_half {m t b : ℕ} (hb : 0 < b) (h : m ≤ b*t) :
    2*m^b ≤ (m+t)^b := by
  by_cases hm : m = 0
  · simp [hm, Nat.ne_of_gt hb]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hm)
  calc
    _ = (m+m)*m^b := by ring
    _ ≤ (m+b*t)*m^b := Nat.mul_le_mul_right _ (Nat.add_le_add_left h _)
    _ ≤ _ := block_aux .. 

abbrev Tape (A : Type*) (b r : ℕ) := Fin (b*r) → A

variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]
  {b r n f : ℕ}

def miss (b r : ℕ) (S : Finset A) : Finset (Tape A b r) :=
  univ.filter fun w => ∀ i, w i ∉ S

theorem miss_count (S : Finset A) (hb : 0 < b) (h : Fintype.card A ≤ b*S.card) :
    2^r * (miss b r S).card ≤ Fintype.card (Tape A b r) := by
  let pack : ↥(miss b r S) → (Fin (b*r) → ↥(Sᶜ)) :=
    fun w i => ⟨w.val i, mem_compl.mpr ((mem_filter.mp w.property).2 i)⟩
  have hinj : Function.Injective pack := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  have hc := Fintype.card_le_of_injective pack hinj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, card_compl] at hc
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul, ← mul_pow, pow_mul]
  apply Nat.pow_le_pow_left
  have hm := S.card_le_univ
  simpa only [Nat.sub_add_cancel hm] using block_half (m := Fintype.card A - S.card)
    (t := S.card) hb ((Nat.sub_le _ _).trans h)

def bad (b r : ℕ) (S : I → Finset A) : Finset (Tape A b r) :=
  (univ.filter fun i => Fintype.card A ≤ b*(S i).card).biUnion fun i => miss b r (S i)

theorem hits {S : I → Finset A} {w : Tape A b r} (hw : w ∉ bad b r S)
    (i : I) (hi : Fintype.card A ≤ b*(S i).card) : ∃ j, w j ∈ S i := by
  by_contra! hn
  exact hw (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,
    mem_filter.mpr ⟨mem_univ _,hn⟩⟩)

theorem bad_count (S : I → Finset A) (hb : 0 < b) :
    2^r * (bad b r S).card ≤ Fintype.card I * Fintype.card (Tape A b r) := by
  let U := univ.filter fun i => Fintype.card A ≤ b*(S i).card
  unfold bad
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [Finset.mul_sum]
  refine (sum_le_sum (s := U) (g := fun _ => Fintype.card (Tape A b r))
    (fun i hi => miss_count (S i) hb (mem_filter.mp hi).2)).trans ?_
  rw [sum_const]
  exact Nat.mul_le_mul_right _ U.card_le_univ

def rounds (n f : ℕ) := Nat.clog 2 (n+1) * (6*f)

theorem failure_bound (S : I → Finset A) (hb : 0 < b) (hf : 0 < f)
    (hi : Fintype.card I ≤ (n+1)^(f+2)) :
    (n+1)^(3*f) * (bad b (rounds n f) S).card ≤ Fintype.card (Tape A b (rounds n f)) := by
  have hp : 0 < (n+1)^(f+2) := by positivity
  apply Nat.le_of_mul_le_mul_left _ hp
  have h : (n+1)^(f+2) * (n+1)^(3*f) ≤ 2^(rounds n f) := by
    rw [← pow_add, rounds, pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < n+1) (by omega : f+2+3*f ≤ 6*f)).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ h).trans ((bad_count S hb).trans (Nat.mul_le_mul_right _ hi))

theorem exists_good [Nonempty A] (S : I → Finset A) (hb : 0 < b) (hf : 0 < f)
    (hn : 0 < n) (hi : Fintype.card I ≤ (n+1)^(f+2)) :
    ∃ w, w ∉ bad b (rounds n f) S := by
  by_contra! h
  have he : bad b (rounds n f) S = univ := eq_univ_of_forall h
  have hh := failure_bound S hb hf hi
  rw [he, card_univ] at hh
  have hp := Fintype.card_pos (α := Tape A b (rounds n f))
  have ht : 1 < (n+1)^(3*f) := lt_of_lt_of_le (by omega : 1 < n+1) (Nat.le_self_pow (by omega) _)
  exact (not_lt_of_ge (by simpa using hh : (n+1)^(3*f) * Fintype.card (Tape A b (rounds n f)) ≤ 1 * Fintype.card (Tape A b (rounds n f)))) (Nat.mul_lt_mul_of_pos_right ht hp)

end VFTEmulators
