import PathDiscrepancy.Lower

/-! Section 9. Explicit partial-coloring loss from [53], Lemma 5.
Use a support fraction 1/k and a dyadic size bound. No privacy lower bound is assumed. -/
namespace PathDiscrepancy
open Finset
variable {V I : Type*} [DecidableEq V]
variable {P : Finset I} {row : I → Finset V} {Y Z S : Finset V} {k r d : ℕ}

def colorable (P : Finset I) (row : I → Finset V) (Y : Finset V) (d : ℕ) : Prop :=
  ∃ c : V → Bool, ∀ i ∈ P, (linearAnswer Y (row i) c).natAbs ≤ d

def partialBound (P : Finset I) (row : I → Finset V) (S : Finset V) (k d : ℕ) : Prop :=
  ∀ Y ⊆ S, ∃ T ⊆ Y, Y.card ≤ k * T.card ∧ colorable P row T d

theorem colorable.extend {e : ℕ} (sub : Z ⊆ Y)
    (left : colorable P row Z d) (right : colorable P row (Y \ Z) e) :
    colorable P row Y (d+e) := by
  obtain ⟨c,hc⟩ := left
  obtain ⟨b,hb⟩ := right
  let f := fun x => if x ∈ Z then c x else b x
  refine ⟨f, fun i hi => ?_⟩
  have eq : linearAnswer Y (row i) f =
      linearAnswer Z (row i) c + linearAnswer (Y \ Z) (row i) b := by
    unfold linearAnswer
    have dis : Disjoint Z (Y \ Z) :=
      disjoint_left.mpr fun _ hz hy => (mem_sdiff.mp hy).2 hz
    conv_lhs => rw [← union_sdiff_of_subset sub, sum_union dis]
    congr 1
    · exact sum_congr rfl fun x hx => by simp [f,hx]
    · exact sum_congr rfl fun x hx => by simp [f,(mem_sdiff.mp hx).2]
  rw [eq]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hc i hi) (hb i hi))

/-- Every k steps reduce the power-of-two bound on the number of uncolored
columns by one exponent. Empty ground sets require no steps. -/
theorem complete_partial (h : partialBound P row S k d) (pos : 0 < k)
    (sub : Y ⊆ S) (size : Y.card < 2^r) : colorable P row Y (r*k*d) := by
  induction r generalizing Y with
  | zero =>
    have : Y = ∅ := by simpa using size
    subst Y
    exact ⟨fun _ => true, fun _ _ => by simp [linearAnswer]⟩
  | succ r ih =>
    have inner : ∀ j : ℕ, ∀ U ⊆ S, k * U.card < (k+j) * 2^r →
        colorable P row U ((r*k+j)*d) := by
      intro j
      induction j with
      | zero =>
        intro U hu hh
        simp only [add_zero] at hh ⊢
        exact ih hu (Nat.lt_of_mul_lt_mul_left hh)
      | succ j rec =>
        intro U hu hh
        by_cases small : U.card < 2^r
        · obtain ⟨c,hc⟩ := ih hu small
          exact ⟨c, fun i hi => (hc i hi).trans (Nat.mul_le_mul_right _ (by omega))⟩
        obtain ⟨T, ht, many, low⟩ := h U hu
        have next : k * (U \ T).card < (k+j)*2^r := by
          rw [card_sdiff_of_subset ht, Nat.mul_sub]
          rw [← Nat.add_assoc, Nat.succ_mul] at hh
          have le := Nat.mul_le_mul_left k (card_le_card ht)
          omega
        rw [show (r*k+(j+1))*d = d + (r*k+j)*d by ring]
        exact low.extend ht (rec _ (sdiff_subset.trans hu) next)
    rw [Nat.succ_mul]
    apply inner k Y sub
    rw [pow_succ] at size
    apply (Nat.mul_lt_mul_of_pos_left size pos).trans_le
    exact le_of_eq (by ring)

/-- A large ordinary hereditary witness forces a large hereditary partial
witness. Restricting T to nonzero support models entries in {0, ±1}. -/
theorem lowerWitness.partial_obstruction {n B : ℕ} (h : lowerWitness P S row n B)
    (pos : 0 < k) (size : S.card < 2^r) (small : B * (r*k*d)^4 < n) :
    ¬ partialBound P row S k d := by
  intro easy
  obtain ⟨Y,sub,hard⟩ := h
  obtain ⟨c,hc⟩ := complete_partial easy pos sub ((card_le_card sub).trans_lt size)
  obtain ⟨i,hi,lb⟩ := hard c
  exact small.not_ge (lb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hc i hi) _)))

end PathDiscrepancy
