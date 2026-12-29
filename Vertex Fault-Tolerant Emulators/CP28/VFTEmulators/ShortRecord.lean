import VFTEmulators.Position
namespace VFTEmulators.Record
open Finset
noncomputable section
open scoped Classical
variable {I P J : Type} [DecidableEq I] [Fintype I] {T : ℕ}
  {w : I → ℕ} {s : P → Finset I} {F : J → Finset P}
local notation "M" => Fintype.card (Draw w)
local notation "C" => Fintype.card I
def leftOver (s : P → Finset I) (F : J → Finset P) (B : Finset J) (U : Finset I) :=
  B.filter fun j => ¬ found s (F j) U

theorem round (hw : ∀ i, 0 < w i) (ht : 0 < T)
    (B : Finset J) (pos : ∀ j ∈ B, (F j).Nonempty)
    (cap : ∀ j ∈ B, Spread w T (F j) s)
    (len : ∀ j ∈ B, ∀ p ∈ F j, 3*(s p).card ≤ T) :
    ∃ U : Finset I, (∑ i ∈ U, w i) ≤ 5*C ∧
      6*(leftOver s F B U).card ≤ 5*B.card := by
  by_cases n : B.Nonempty
  · by_cases h : 0 < C
    · let cost := fun x : Draw w => ∑ i ∈ chooseSet x, w i
      let bad := fun x : Draw w => (leftOver s F B (chooseSet x)).card
      have costSum : ∑ x, cost x = C*M := by
        unfold cost
        simp_rw [chooseSet,sum_filter]
        rw [sum_comm]
        have avg (i : I) : (∑ x : Draw w, if (x i).val = 0 then w i else 0) = M := by
          simpa [chooseSet] using single hw i
        simp [avg]
      have badSum : 3*(∑ x, bad x) ≤ B.card*(2*M) := by
        have e (x : Draw w) : bad x =
            ∑ j ∈ B, if ¬ found s (F j) (chooseSet x) then 1 else 0 := by
          rw [sum_boole,Nat.cast_id]; rfl
        simp_rw [e]
        rw [sum_comm,mul_sum]
        conv_rhs => rw [← smul_eq_mul,← sum_const]
        apply sum_le_sum
        intro j hj
        rw [sum_boole,Nat.cast_id]
        have a := third hw (pos j hj) (cap j hj) ht (len j hj)
        have b := card_filter_add_card_filter_not (s := univ)
          (fun x : Draw w => found s (F j) (chooseSet x))
        rw [card_univ] at b
        omega
      have avg : ∑ x, (6*C*bad x+B.card*cost x) ≤ ∑ _ : Draw w, 5*C*B.card := by
        rw [sum_add_distrib,← mul_sum,← mul_sum,costSum,sum_const,card_univ,smul_eq_mul]
        nlinarith [Nat.mul_le_mul_left (2*C) badSum]
      have : Nonempty (Draw w) := ⟨fun i => ⟨0,hw i⟩⟩
      obtain ⟨x,_,le⟩ := exists_le_of_sum_le univ_nonempty avg
      refine ⟨chooseSet x,?_,?_⟩
      · change cost x ≤ _
        apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr n)
        nlinarith
      · change 6*bad x ≤ _
        apply Nat.le_of_mul_le_mul_left _ h
        nlinarith
    refine ⟨univ,?_,?_⟩
    · rw [show (univ : Finset I) = ∅ from card_eq_zero.mp (by rw [card_univ];omega)]
      simp
    have all (j) (hj : j ∈ B) : found s (F j) univ :=
      let ⟨p,hp⟩ := pos j hj
      ⟨p,hp,subset_univ _⟩
    rw [show leftOver s F B univ = ∅ from filter_eq_empty_iff.mpr
      (fun j hj no => no (all j hj))]
    simp
  refine ⟨∅,by simp,?_⟩
  simp [leftOver,not_nonempty_iff_eq_empty.mp n]

theorem repeatRound (hw : ∀ i, 0 < w i) (ht : 0 < T)
    (B : Finset J) (pos : ∀ j ∈ B, (F j).Nonempty)
    (cap : ∀ j ∈ B, Spread w T (F j) s)
    (len : ∀ j ∈ B, ∀ p ∈ F j, 3*(s p).card ≤ T) (r : ℕ) :
    ∃ U : Finset I, (∑ i ∈ U, w i) ≤ r*(5*C) ∧
      6^r*(leftOver s F B U).card ≤ 5^r*B.card := by
  induction r with
  | zero => exact ⟨∅,by simp,by simpa using card_le_card (show leftOver s F B ∅ ⊆ B from filter_subset ..)⟩
  | succ r ih =>
    obtain ⟨U,c,h⟩ := ih
    have sub : leftOver s F B U ⊆ B := filter_subset ..
    obtain ⟨V,d,g⟩ := round hw ht _ (fun j hj => pos j (sub hj))
      (fun j hj => cap j (sub hj)) (fun j hj => len j (sub hj))
    refine ⟨U ∪ V,?_,?_⟩
    · rw [Nat.succ_mul]
      apply le_trans _ (Nat.add_le_add c d)
      exact le_trans (Nat.le_add_right _ (∑ i ∈ U ∩ V, w i)) sum_union_inter.le
    have inc : leftOver s F B (U ∪ V) ⊆ leftOver s F (leftOver s F B U) V := by
      intro j hj
      obtain ⟨m,no⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨m,?_⟩,?_⟩
      · rintro ⟨p,hp,a⟩
        exact no ⟨p,hp,a.trans subset_union_left⟩
      rintro ⟨p,hp,a⟩
      exact no ⟨p,hp,a.trans subset_union_right⟩
    rw [pow_succ,pow_succ,mul_assoc]
    refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 6 (card_le_card inc)).trans g)).trans ?_
    nlinarith

/-- One common short record hits every family, including overlapping families. -/
theorem short (hw : ∀ i, 0 < w i) (ht : 0 < T)
    (B : Finset J) (pos : ∀ j ∈ B, (F j).Nonempty)
    (cap : ∀ j ∈ B, Spread w T (F j) s)
    (len : ∀ j ∈ B, ∀ p ∈ F j, 3*(s p).card ≤ T)
    {r : ℕ} (size : B.card < 2^r) :
    ∃ U : Finset I, (∑ i ∈ U, w i) ≤ (4*r)*(5*C) ∧
      ∀ j ∈ B, ∃ p ∈ F j, s p ⊆ U := by
  obtain ⟨U,c,h⟩ := repeatRound hw ht B pos cap len (4*r)
  refine ⟨U,c,?_⟩
  intro j hj
  by_contra no
  have n := card_pos.mpr (show (leftOver s F B U).Nonempty from
    ⟨j,mem_filter.mpr ⟨hj,no⟩⟩)
  have big : 5^(4*r)*B.card < 6^(4*r) := by
    refine (Nat.mul_lt_mul_of_pos_left size (by positivity : 0 < 5^(4*r))).trans_le ?_
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  exact big.not_ge ((Nat.le_mul_of_pos_right _ n).trans h)
end
end VFTEmulators.Record
