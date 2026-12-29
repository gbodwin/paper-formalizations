import Amplification.Counting
open Finset
open scoped Classical
namespace Final
noncomputable section
variable {X Y : Type}
def face (f : X → Y → Prop) (P : Finset X) (v : Y) := P.filter (fun p => f p v)

/-- Treat copies as distinct records. Repeat the low-degree deletion with fixed threshold. -/
theorem peel (f : X → Y → Prop) (P : Finset X) (T : Finset Y) (a : ℕ) :
    ∃ Q ⊆ P, P.card ≤ Q.card + T.card*a ∧
      ∀ v ∈ T, face f Q v = ∅ ∨ a ≤ (face f Q v).card := by
  induction T using Finset.strongInductionOn generalizing P with
  | _ T ih =>
    by_cases h : ∀ v ∈ T, face f P v = ∅ ∨ a ≤ (face f P v).card
    · exact ⟨P,Subset.rfl,Nat.le_add_right ..,h⟩
    push Not at h
    obtain ⟨v,hv,_,small⟩ := h
    let R := P \ face f P v
    have cnt : R.card + (face f P v).card = P.card :=
      card_sdiff_add_card_eq_card (filter_subset ..)
    obtain ⟨Q,hq,cq,g⟩ := ih _ (erase_ssubset hv) R
    refine ⟨Q,hq.trans sdiff_subset,?_,?_⟩
    · have eq := card_erase_add_one hv
      have mul := congrArg (· * a) eq
      rw [Nat.succ_mul] at mul
      omega
    intro w hw
    by_cases e : w = v
    · subst w
      left
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hm,hf⟩ := mem_filter.mp hp
      obtain ⟨hP,hf'⟩ := mem_sdiff.mp (hq hm)
      exact hf' (mem_filter.mpr ⟨hP,hf⟩)
    · exact g _ (mem_erase.mpr ⟨e,hw⟩)

/-- With c records, floor(c/a) clones and unit imbalance, all clone sizes lie in [a,2a]. -/
theorem clone {a c : ℕ} (ha : 0 < a) (hc : a ≤ c)
    (load : Fin (c/a) → ℕ) (sum : ∑ i, load i = c)
    (even : ∀ i j, load i ≤ load j + 1) (j : Fin (c/a)) :
    a ≤ load j ∧ load j ≤ 2*a := by
  have pos := Nat.div_pos hc ha
  constructor
  · by_contra! bad
    have lt : ∑ i, load i < ∑ _i : Fin (c/a), a :=
      sum_lt_sum (fun i _ => (even i j).trans bad) ⟨j,mem_univ _,bad⟩
    rw [sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at lt
    exact lt.not_ge (Nat.div_mul_le_self ..)
  · by_contra! bad
    have lt : ∑ _i : Fin (c/a), 2*a < ∑ i, load i :=
      sum_lt_sum (fun i _ => by have := even j i; omega) ⟨j,mem_univ _,bad⟩
    rw [sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at lt
    have ub := Nat.lt_div_mul_add (a := c) ha
    have lb := Nat.le_mul_of_pos_left a pos
    rw [mul_left_comm] at lt
    omega

/-- Consequences of the corrected counting convention with two distinct ends per record. -/
theorem recount {p t q u a : ℕ} (ht : 0 < t) (ha : 0 < a)
    (fixa : a = p / (2*t)) (loss : p ≤ q + t*a) (sub : q ≤ p)
    (low : u*a ≤ 2*q) (high : 2*q ≤ u*(2*a)) :
    p ≤ 2*q ∧ t ≤ u ∧ u < 8*t := by
  have lo : a*(2*t) ≤ p := fixa ▸ Nat.div_mul_le_self p _
  have hi : p < a*(2*t)+2*t := by rw [fixa]; exact Nat.lt_div_mul_add (by omega)
  have l : t*a ≤ u*a := by nlinarith
  have h : u*a < 8*t*a := by nlinarith
  exact ⟨by nlinarith,Nat.le_of_mul_le_mul_right l ha,
    lt_of_not_ge fun e => h.not_ge (Nat.mul_le_mul_right _ e)⟩
end
end Final
