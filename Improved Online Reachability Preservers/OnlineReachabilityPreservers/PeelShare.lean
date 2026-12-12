import OnlineReachabilityPreservers.PeelRates

/-! Pay for one erasure per surviving certificate while retaining a
prescribed fraction of the input, using only integer inequalities. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Peel
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {b d m n : ℕ}

/-- The expected number selected minus the expected charge suffices
to keep a fraction m/n. -/
def Pays (U : Finset α) (C : Finset (Finset α)) (m n b d : ℕ) (a : α → ℕ) : Prop :=
  b^(d+1)*(m*U.card) + n*charge a b d C ≤ n*b^d*(∑ x ∈ U, a x)

theorem Pays.sample {U : Finset α} {C : Finset (Finset α)} {a : α → ℕ}
    (pay : Pays U C m n b d a) (pos : 0 < b) (rates : ∀ x, a x ≤ b) :
    ∃ S ⊆ U, m*U.card + n*(C.filter (· ⊆ S)).card ≤ n*S.card := by
  have pick (x) : ∃ A : Finset (Fin b), A ⊆ univ ∧ A.card = a x :=
    le_card_iff_exists_subset_card.mp (by simpa using rates x)
  choose A _ size using pick
  let N := Fintype.card (α → Fin b)
  let S (f : α → Fin b) := U.filter fun x => f x ∈ A x
  let L (f : α → Fin b) := C.filter fun e => ∀ x ∈ e, f x ∈ A x
  have cost := selection_loss a A size C pos d
  have keep := selection_gain a A size U
  have total : N*(m*U.card)+n*(∑ f, (L f).card) ≤ n*(∑ f, (S f).card) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos pos (d+1))
    calc
      _ = b^(d+1)*(m*U.card)*N + n*(b^(d+1)*(∑ f, (L f).card)) := by ring
      _ ≤ b^(d+1)*(m*U.card)*N + n*(charge a b d C*N) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left n cost) _
      _ = (b^(d+1)*(m*U.card)+n*charge a b d C)*N := by ring
      _ ≤ n*b^d*(∑ x ∈ U, a x)*N := Nat.mul_le_mul_right _ pay
      _ = n*b^d*(b*(∑ f, (S f).card)) := by rw [mul_assoc,← keep]
      _ = _ := by ring
  let _ : Nonempty (Fin b) := ⟨⟨0,pos⟩⟩
  by_contra! bad
  have lt (f : α → Fin b) : n*(S f).card < m*U.card + n*(L f).card := by
    refine (bad (S f) (filter_subset ..)).trans_le (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (card_le_card ?_)) _)
    intro e h
    obtain ⟨he,sub⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨he,fun x hx => (mem_filter.mp (sub hx)).2⟩
  have all := sum_lt_sum_of_nonempty (univ_nonempty (α := α → Fin b)) (fun f _ => lt f)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,← mul_sum] at all
  exact all.not_ge total

theorem Pays.keep {U : Finset α} {C : Finset (Finset α)} {a : α → ℕ}
    (pay : Pays U C m n b d a) (pos : 0 < b) (rates : ∀ x, a x ≤ b)
    (large : ∀ e ∈ C, e.Nonempty) :
    ∃ K ⊆ U, m*U.card ≤ n*K.card ∧ ∀ e ∈ C, ¬ e ⊆ K := by
  classical
  obtain ⟨S,sub,gain⟩ := pay.sample pos rates
  let B := C.filter (· ⊆ S)
  have each (e : B) : e.val.Nonempty := large _ (mem_filter.mp e.property).1
  choose chooseOne on using each
  let D := univ.image chooseOne
  have small : D.card ≤ B.card := card_image_le.trans (by simp)
  let K := S \ D
  have part : K ⊆ S := sdiff_subset ..
  refine ⟨K,part.trans sub,?_,?_⟩
  · have count : S.card ≤ K.card + B.card := by
      have side : (S ∩ D).card ≤ B.card := (card_le_card inter_subset_right).trans small
      exact (card_sdiff_add_card_inter S D).symm.le.trans (Nat.add_le_add_left side _)
    change m*U.card + n*B.card ≤ n*S.card at gain
    have := gain.trans (Nat.mul_le_mul_left n count)
    rw [mul_add] at this
    omega
  intro e he inside
  let t : B := ⟨e,mem_filter.mpr ⟨he,inside.trans part⟩⟩
  exact (mem_sdiff.mp (inside (on t))).2 (mem_image_of_mem chooseOne (mem_univ t))

end OnlineReachabilityPreservers.Peel
