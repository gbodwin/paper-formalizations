import FixedStretch.Wedges

namespace FixedStretch.Transfer
open Finset
attribute [local instance] Classical.propDecidable
variable {X Z : Type} [DecidableEq X]

def manyLabels (S : Finset X) (N : Finset Z) (J : Z → Finset X) (T : ℕ) :=
  S.filter fun x => T ≤ (N.filter fun z => x ∈ J z).card

/-- A complete rectangle on a small prescribed side would have been
removed before running the cycle count. -/
def NoPatch (S : Finset X) (N : Finset Z) (J : Z → Finset X) (T t : ℕ) :=
  ∀ A ⊆ N, T ≤ A.card → (S.filter fun x => ∀ z ∈ A, x ∈ J z).card ≤ t

theorem rare (S : Finset X) (N : Finset Z) (J : Z → Finset X) (T t : ℕ)
    (hn : NoPatch S N J T t) :
    (manyLabels S N J T).card ≤ 2^N.card*t := by
  let cover (A : Finset Z) := if T ≤ A.card then S.filter fun x => ∀ z ∈ A, x ∈ J z else ∅
  have sub : manyLabels S N J T ⊆ N.powerset.biUnion cover := by
    intro x hx
    obtain ⟨h,he⟩ := mem_filter.mp hx
    refine mem_biUnion.mpr ⟨_,mem_powerset.mpr (filter_subset (fun z => x ∈ J z) N),?_⟩
    unfold cover
    rw [ite_eq_left he]
    exact mem_filter.mpr ⟨h,fun z hz => (mem_filter.mp hz).2⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  apply le_trans (b := ∑ _A ∈ N.powerset, t)
  · apply sum_le_sum
    intro A hA
    unfold cover
    split
    · exact hn A (mem_powerset.mp hA) (by assumption)
    simp
  simp

theorem high_degree (S : Finset X) (N : Finset Z) (J : Z → Finset X) (T t Q b : ℕ)
    (hn : NoPatch S N J T t) (hj : ∀ z ∈ N, b ≤ (S ∩ J z).card)
    (hq : S.card*T + 2^Q*t*Q < Q*b) : N.card < Q := by
  by_contra! h
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq h
  have hr := rare S A J T t (fun B hb => hn B (hb.trans ha))
  rw [he] at hr
  let degree (x : X) := (A.filter fun z => x ∈ J z).card
  have eq : ∑ z ∈ A, (S ∩ J z).card = ∑ x ∈ S, degree x := by
    have e (z : Z) : S ∩ J z = S.filter fun x => x ∈ J z := by ext; simp
    unfold degree
    simp_rw [e,card_filter]
    rw [sum_comm]
  have hsum : Q*b ≤ ∑ x ∈ S, degree x := by
    rw [← eq,← he,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun z hz => hj z (ha hz)
  apply hq.not_ge
  apply hsum.trans
  rw [← sum_filter_add_sum_filter_not S (fun x => T ≤ degree x),add_comm]
  apply Nat.add_le_add
  · apply le_trans (b := ∑ _x ∈ S with ¬ T ≤ degree _x, T)
    · exact sum_le_sum fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  · apply le_trans (b := ∑ _x ∈ manyLabels S A J T, Q)
    · exact sum_le_sum fun x _ => (card_filter_le _ _).trans_eq he
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hr

theorem few_saturated (S : Finset X) (N : Finset Z) (J : Z → Finset X) (T t Q b : ℕ)
    (hn : NoPatch S N J T t) (hj : ∀ z ∈ N, b ≤ (S ∩ J z).card)
    (hq : S.card*T + 2^Q*t*Q < Q*b) :
    (manyLabels S N J T).card ≤ 2^Q*t :=
  (rare S N J T t hn).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (high_degree S N J T t Q b hn hj hq).le))

end FixedStretch.Transfer
